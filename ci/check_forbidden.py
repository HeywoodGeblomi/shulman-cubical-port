import re, sys, pathlib

FORBIDDEN = [
    (re.compile(r'(?<![\w\'.-])postulate(?![\w\'-])'), 'postulate'),
    (re.compile(r'TERMINATING'), 'TERMINATING'),
    (re.compile(r'\{!'), 'hole {!'),
]

def strip_comments(src):
    """Blank out comments, keeping newlines so line numbers stay right."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i+2]
        if depth == 0 and src[i:i+3] == '{-#':       # pragma: keep
            j = src.find('#-}', i)
            j = n if j < 0 else j + 3
            out.append(src[i:j]); i = j
        elif two == '{-':
            depth += 1; out.append('  '); i += 2
        elif depth > 0 and two == '-}':
            depth -= 1; out.append('  '); i += 2
        elif depth > 0:
            out.append('\n' if src[i] == '\n' else ' '); i += 1
        elif two == '--' and (i + 2 >= n or src[i+2].isspace() or src[i+2].isalnum() or src[i+2] in '(){};,"\'' ) and (i == 0 or src[i-1].isspace() or src[i-1] in '(){};'):
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        else:
            out.append(src[i]); i += 1
    return ''.join(out)

bad = 0
files = []
for d in sys.argv[1:]:
    p = pathlib.Path(d)
    files += sorted(p.rglob('*.agda')) if p.is_dir() else [p]
if not files:
    print('check_forbidden: no .agda files found'); sys.exit(2)
for f in files:
    for ln, line in enumerate(strip_comments(f.read_text()).split('\n'), 1):
        for rx, name in FORBIDDEN:
            if rx.search(line):
                print(f'{f}:{ln}: forbidden {name}: {line.strip()}'); bad += 1
print(f'check_forbidden: scanned {len(files)} files, {bad} violation(s)')
sys.exit(1 if bad else 0)
