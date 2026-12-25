"""Automated GitHub CommonMark + MathJax integrity audit for all repository Markdown files.

Runs fast offline static checks as part of `python3 -m unittest discover -s tests -q`,
and supports `--live-github` CLI verification against GitHub's live `/markdown` API (`gh api /markdown`).
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

# Documentation files that intentionally display raw `$` / `` $`...`$ `` syntax as meta-examples
META_DOC_FILES = {
    "AGENTS.md",
    "research/WORKFLOW.md",
}

EXCLUDED_PREFIXES = (
    ".git/",
    ".agents/",
    "formal/.lake/",
    "formal_mathlib/.lake/",
    "native/target/",
)

LATEX_CMD_RE = re.compile(
    r"\\(?:mathbb|mathcal|mathrm|lambda|Phi|sum|frac|le|ge|equiv|cdot|ast|"
    r"infty|varprojlim|perp|alpha|beta|gamma|chi|tau|sigma|pi|rho|mid|in|to|"
    r"lvert|rvert|lVert|rVert|lbrace|rbrace|binom|lfloor|rfloor|text|operatorname)\b"
)


def list_repo_markdown_files() -> list[str]:
    files = sorted(glob.glob("**/*.md", root_dir=REPO_ROOT, recursive=True))
    return [f for f in files if not f.startswith(EXCLUDED_PREFIXES)]


def _balanced_braces(tex: str) -> bool:
    cleaned = re.sub(r"\\[{}]", "", tex)
    depth = 0
    for ch in cleaned:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def _check_tex_syntax(rel_path: str, ln: int, tex: str, issues: list[tuple[str, int, str, str]]) -> None:
    if r"\operatorname" in tex:
        issues.append((rel_path, ln, "R4_OPERATORNAME", tex[:100]))
    if not _balanced_braces(tex):
        issues.append((rel_path, ln, "R14_UNBALANCED_BRACES", tex[:100]))
    if re.search(r"(?<!\\)%", tex):
        issues.append((rel_path, ln, "R15_UNESCAPED_PERCENT", tex[:100]))
    n_left = len(re.findall(r"\\left(?![a-zA-Z])", tex))
    n_right = len(re.findall(r"\\right(?![a-zA-Z])", tex))
    if n_left != n_right:
        issues.append((rel_path, ln, "R15_UNBALANCED_LEFT_RIGHT", tex[:100]))
    begins = re.findall(r"\\begin\{([^}]+)\}", tex)
    ends = re.findall(r"\\end\{([^}]+)\}", tex)
    if sorted(begins) != sorted(ends):
        issues.append((rel_path, ln, "R15_UNBALANCED_ENV", tex[:100]))


def audit_markdown_static(rel_path: str) -> list[tuple[str, int, str, str]]:
    """Run all 14 static GitHub CommonMark + MathJax checks on a single Markdown file."""
    issues: list[tuple[str, int, str, str]] = []
    is_meta = rel_path in META_DOC_FILES
    lines = (REPO_ROOT / rel_path).read_text(encoding="utf-8").splitlines()

    in_fence = False
    fence_char = ""
    fence_info = ""
    math_block_lines: list[str] = []
    math_block_start = 0

    prev_blank = True
    in_list = False
    list_content_indent = 0

    for idx, line in enumerate(lines, 1):
        stripped = line.lstrip(" ")
        indent = len(line) - len(stripped)

        # Fenced code / math block open or close
        m_fence = re.match(r"^(\s*)(`{3,}|~{3,})(.*)$", line)
        if m_fence:
            f_ind = len(m_fence.group(1))
            f_tok = m_fence.group(2)
            f_info = m_fence.group(3).strip()
            if not in_fence:
                in_fence = True
                fence_char = f_tok[0]
                fence_info = f_info
                if f_info == "math":
                    math_block_lines = []
                    math_block_start = idx
                    if f_ind > 0:
                        issues.append((rel_path, idx, "R2_INDENTED_MATH_FENCE", line[:100]))
                # Any column-0 fence terminates an open CommonMark list!
                if f_ind == 0:
                    in_list = False
                    list_content_indent = 0
                prev_blank = False
                continue
            elif f_tok[0] == fence_char and not f_info:
                if fence_info == "math":
                    tex = "\n".join(math_block_lines)
                    _check_tex_syntax(rel_path, math_block_start, tex, issues)
                in_fence = False
                fence_char = ""
                fence_info = ""
                prev_blank = False
                continue

        if in_fence:
            if fence_info == "math":
                math_block_lines.append(line)
            continue

        if not stripped:
            prev_blank = True
            continue

        # Track CommonMark list state to catch indented code blocks (R11)
        m_list = re.match(r"^(\s*)(?:[-*+]|\d+\.)\s+", line)
        if m_list:
            if indent >= 4 and (not in_list or indent >= list_content_indent + 4):
                if "$" in line or LATEX_CMD_RE.search(line):
                    issues.append((rel_path, idx, "R11_INDENTED_CODE_BLOCK_MATH", line[:100]))
            else:
                in_list = True
                list_content_indent = len(m_list.group(0))
        else:
            if prev_blank and indent >= 4 and not in_list:
                if "$" in line or LATEX_CMD_RE.search(line):
                    issues.append((rel_path, idx, "R11_INDENTED_CODE_BLOCK_MATH", line[:100]))
            elif prev_blank and indent == 0:
                in_list = False
                list_content_indent = 0
        prev_blank = False

        if is_meta:
            continue

        is_table_row = stripped.startswith("|")

        # Strip double-backtick code spans (e.g. `` $`...`$ `` in meta/audit logs) first
        s_clean = re.sub(r"``.*?``", "CODE2", line)

        # R2: Raw $$ outside code spans
        if "$$" in s_clean and not re.search(r"`[^`]*\$\$[^`]*`", s_clean):
            issues.append((rel_path, idx, "R2_RAW_DOLLAR_DOLLAR", line[:100]))

        # R13: Math inside Markdown link text [ ... $...$ ... ](url)
        for m in re.finditer(r"\[([^\]]*\$[^\]]*)\]\([^)]+\)", s_clean):
            issues.append((rel_path, idx, "R13_MATH_IN_LINK", m.group(0)[:100]))

        # Audit $`...`$ spans
        for m in re.finditer(r"\$`([^`]+)`\$", s_clean):
            inner = m.group(1)
            _check_tex_syntax(rel_path, idx, inner, issues)
            if is_table_row and "|" in inner:
                issues.append((rel_path, idx, "R9_PIPE_IN_TABLE_MATH", m.group(0)))
            st, en = m.start(), m.end()
            if st > 0 and s_clean[st - 1] in "\"'-":
                issues.append((rel_path, idx, "R5_TOUCHING_OPEN", s_clean[max(0, st - 6):min(len(s_clean), en + 6)]))
            if en < len(s_clean) and s_clean[en] in "\"'":
                issues.append((rel_path, idx, "R5_TOUCHING_CLOSE", s_clean[max(0, st - 6):min(len(s_clean), en + 6)]))

        s_no_btmath = re.sub(r"\$`[^`]+`\$", "MATHBT", s_clean)
        s_no_code_check = re.sub(r"`[^`]+`", "CODE", s_no_btmath)

        # R12: Unmatched $` or `$ remaining outside valid code spans
        if "$`" in s_no_code_check or "`$" in s_no_code_check:
            issues.append((rel_path, idx, "R12_UNMATCHED_BACKTICK_MATH", line[:100]))

        # R9 + R12: Check normal code spans `...`
        for m in re.finditer(r"`([^`]+)`", s_no_btmath):
            code_inner = m.group(1)
            if is_table_row and "|" in code_inner:
                issues.append((rel_path, idx, "R9_PIPE_IN_TABLE_CODE", m.group(0)))
            if LATEX_CMD_RE.search(code_inner) and not re.search(r"\b(rg|grep|git|lake|cargo|python3)\b", line):
                issues.append((rel_path, idx, "R12_LATEX_TRAPPED_IN_CODE", m.group(0)))

        # Audit bare $...$ spans
        dollars = [m.start() for m in re.finditer(r"(?<!\\)\$", s_no_code_check)]
        if len(dollars) % 2 != 0:
            issues.append((rel_path, idx, "R12_ODD_DOLLARS", line[:100]))

        for j in range(0, len(dollars) - 1, 2):
            a, b = dollars[j], dollars[j + 1]
            inner = s_no_code_check[a + 1:b]
            full = s_no_code_check[a:b + 1]
            if inner.startswith(" ") or inner.endswith(" "):
                issues.append((rel_path, idx, "R12_SPACE_INSIDE_BARE_DOLLAR", full))
            if r"\_" in inner:
                issues.append((rel_path, idx, "R1_ESCAPED_UNDERSCORE_BARE", full))
            if "*" in inner:
                issues.append((rel_path, idx, "R3_BARE_STAR", full))
            _check_tex_syntax(rel_path, idx, inner, issues)
            if is_table_row and "|" in inner:
                issues.append((rel_path, idx, "R9_PIPE_IN_TABLE_MATH", full))
            if re.search(r"\\[{}\|,;!:_\\]", inner):
                issues.append((rel_path, idx, "R10_ESCAPED_PUNC_IN_BARE", full))
            if re.search(r"(?:[^A-Za-z0-9]_|_[^A-Za-z0-9])", inner):
                issues.append((rel_path, idx, "R6_PUNC_UNDERSCORE_IN_BARE", full))
            if a > 0 and s_no_code_check[a - 1] in "\"'-":
                issues.append((rel_path, idx, "R5_TOUCHING_OPEN", s_no_code_check[max(0, a - 5):min(len(s_no_code_check), b + 6)]))
            if b + 1 < len(s_no_code_check) and s_no_code_check[b + 1] in "\"'":
                issues.append((rel_path, idx, "R5_TOUCHING_CLOSE", s_no_code_check[max(0, a - 5):min(len(s_no_code_check), b + 6)]))
            if a > 0 and s_no_code_check[a - 1] == "(" and b + 1 < len(s_no_code_check) and s_no_code_check[b + 1] == ")" and inner.endswith(")"):
                issues.append((rel_path, idx, "R8_DOUBLE_PAREN", s_no_code_check[max(0, a - 2):min(len(s_no_code_check), b + 3)]))
            if b + 1 < len(s_no_code_check) and s_no_code_check[b + 1].isdigit():
                issues.append((rel_path, idx, "R12_DIGIT_AFTER_CLOSE_DOLLAR", s_no_code_check[max(0, a - 2):min(len(s_no_code_check), b + 5)]))
            if a > 0 and s_no_code_check[a - 1].isalnum():
                issues.append((rel_path, idx, "R12_ALNUM_BEFORE_OPEN_DOLLAR", s_no_code_check[max(0, a - 5):min(len(s_no_code_check), b + 3)]))

        # R7: Inline math inside *...* italics (excluding **...** bold)
        s_no_bold = re.sub(r"\*\*[^*]+\*\*", "BOLD", s_no_code_check)
        for m in re.finditer(r"(?<!\*)\*([^*]+)\*(?!\*)", s_no_bold):
            if "$" in m.group(1) or "MATHBT" in m.group(1):
                issues.append((rel_path, idx, "R7_MATH_IN_ITALICS", m.group(0)[:80]))

    return issues


def audit_markdown_live_github(rel_path: str) -> list[tuple[str, str, str]]:
    """Verify actual rendered HTML from GitHub's live `/markdown` API (`gh api /markdown`)."""
    if rel_path in META_DOC_FILES:
        return []
    text = (REPO_ROOT / rel_path).read_text(encoding="utf-8")
    if "$" not in text and "```math" not in text:
        return []

    proc = subprocess.run(
        ["gh", "api", "/markdown", "--method", "POST", "--input", "-"],
        input=json.dumps({"text": text, "mode": "gfm"}),
        text=True,
        capture_output=True,
        check=True,
    )
    html = proc.stdout
    bugs: list[tuple[str, str, str]] = []

    # 1. Bare/indented <pre><code> blocks (outside fenced <div class="highlight">) containing math
    html_no_fenced = re.sub(r'<div class="highlight[^"]*">.*?</div>', "", html, flags=re.S)
    for m in re.finditer(r"<pre[^>]*><code[^>]*>(.*?)</code></pre>", html_no_fenced, re.S):
        block = m.group(1)
        if "$`" in block or LATEX_CMD_RE.search(block):
            bugs.append((rel_path, "GH_INDENTED_CODE_BLOCK_MATH", block.strip().replace("\n", " ")[:140]))

    # 2. Validate every <math-renderer>
    for m in re.finditer(r"<math-renderer([^>]*)>(.*?)</math-renderer>", html, re.S):
        attrs, inner = m.group(1), m.group(2)
        if re.search(r"<[a-zA-Z/]", inner):
            bugs.append((rel_path, "GH_HTML_IN_MATH", inner[:140]))
        if r"\operatorname" in inner:
            bugs.append((rel_path, "GH_OPERATORNAME_IN_MATH", inner[:140]))
        if "js-inline-math" in attrs:
            core = inner[1:-1] if inner.startswith("$") and inner.endswith("$") else inner
            if "$" in core:
                bugs.append((rel_path, "GH_NESTED_DOLLAR_INLINE", inner[:140]))
            if not _balanced_braces(core):
                bugs.append((rel_path, "GH_UNBALANCED_BRACES_INLINE", inner[:140]))
            if re.search(r"\\in\s*\{|\\notin\s*\{", core):
                bugs.append((rel_path, "GH_STRIPPED_SET_BRACE_INLINE", inner[:140]))
        elif "js-display-math" in attrs:
            core = inner[2:-2] if inner.startswith("$$") and inner.endswith("$$") else inner
            if not _balanced_braces(core):
                bugs.append((rel_path, "GH_UNBALANCED_BRACES_DISPLAY", inner[:140]))

    # 3. Unrendered $ anywhere outside <math-renderer>, <pre>, <code>
    no_math = re.sub(r"<math-renderer[^>]*>.*?</math-renderer>", "", html, flags=re.S)
    no_pre = re.sub(r"<pre[^>]*>.*?</pre>", "", no_math, flags=re.S)
    no_code = re.sub(r"<code[^>]*>.*?</code>", "", no_pre, flags=re.S)
    for m in re.finditer(r".{0,35}\$.{0,35}", no_code):
        bugs.append((rel_path, "GH_UNRENDERED_DOLLAR", m.group(0).replace("\n", " ")))

    # 4. LaTeX commands trapped inside inline <code> (ignore literal delimiter meta-placeholder "$`...`$")
    for m in re.finditer(r"<code[^>]*>(.*?)</code>", no_pre, re.S):
        inner = m.group(1)
        if inner.strip() == "$`...`$":
            continue
        if LATEX_CMD_RE.search(inner) or "$`" in inner:
            bugs.append((rel_path, "GH_LATEX_TRAPPED_IN_CODE", inner[:120]))

    # 5. Corrupted GFM table column counts
    for tm in re.finditer(r"<table[^>]*>(.*?)</table>", html, re.S):
        tbl = tm.group(1)
        if "</tr>" not in tbl:
            continue
        ths = len(re.findall(r"<th\b", tbl.split("</tr>")[0]))
        if ths > 0:
            for r_idx, row in enumerate(re.findall(r"<tr>(.*?)</tr>", tbl, re.S)[1:], 1):
                tds = len(re.findall(r"<td\b", row))
                if tds != ths:
                    bugs.append((rel_path, "GH_BROKEN_TABLE_COLS", f"row {r_idx}: {tds} != {ths}"))

    return bugs


class TestMarkdownMathJaxIntegrity(unittest.TestCase):
    def test_all_markdown_files_pass_static_mathjax_audit(self) -> None:
        all_issues: list[tuple[str, int, str, str]] = []
        for rel_path in list_repo_markdown_files():
            all_issues.extend(audit_markdown_static(rel_path))
        if all_issues:
            preview = "\n".join(f"  {p}:{ln} [{code}] {txt}" for p, ln, code, txt in all_issues[:40])
            self.fail(f"Found {len(all_issues)} GitHub CommonMark/MathJax defects:\n{preview}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit repository Markdown files for GitHub MathJax defects.")
    parser.add_argument("--live-github", action="store_true", help="Also verify via `gh api /markdown`.")
    parser.add_argument("files", nargs="*", help="Optional subset of relative Markdown paths.")
    args = parser.parse_args()

    targets = args.files if args.files else list_repo_markdown_files()
    static_issues: list[tuple[str, int, str, str]] = []
    for p in targets:
        static_issues.extend(audit_markdown_static(p))

    print(f"STATIC_AUDIT: scanned={len(targets)} issues={len(static_issues)}")
    for p, ln, code, txt in static_issues:
        print(f"  {p}:{ln} [{code}] {txt}")

    live_issues: list[tuple[str, str, str]] = []
    if args.live_github:
        for p in targets:
            live_issues.extend(audit_markdown_live_github(p))
        print(f"LIVE_GITHUB_AUDIT: scanned={len(targets)} issues={len(live_issues)}")
        for p, code, txt in live_issues:
            print(f"  {p} [{code}] {txt}")

    return 0 if (not static_issues and not live_issues) else 1


if __name__ == "__main__":
    sys.exit(main())
