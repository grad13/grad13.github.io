# `publish/10-limit-purged/lean/` — Standalone Lean 4 Formalization

Self-contained Mathlib `v4.35.0` package (`Paper.lean` + 5 modular `Paper/*.lean` files; `0 sorry`, `0 admit`, `0 warnings`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

## Verification

Inside the repository workspace:

```bash
./hammer/code/hammer gate publish/10-limit-purged
```

For standalone external reproduction (using `lakefile.public.toml` as `lakefile.toml`):

```bash
lake exe cache get && lake --fail-fast build Paper
```
