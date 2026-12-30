# Selected modules from OpenAI Math

The files under `OAI/` come from the [Lean library of OpenAI Math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), commit `0364b3e06d1c3b91010358658966a9ae79491f15`. The upstream [Apache License 2.0](LICENSE) is included. The original library uses Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The selected modules are used here with Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The separate FixedPointTheorems dependency is from [Harfe's repository](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838). Its sources and license are distributed separately.

## Changes for CGT

The files below carry change notices. Other included Lean files are byte-for-byte copies of the upstream library.

- `OAI/LinearAlgebra/MatrixExponent/Assembly/FreezeInput/Retain.lean`
- `OAI/LinearAlgebra/MatrixExponent/Coloring/Run.lean`
- `OAI/LinearAlgebra/MatrixExponent/Lookup/Scan.lean`
- `OAI/LinearAlgebra/MatrixExponent/Routing/Control/Keys.lean`
- `OAI/LinearAlgebra/MatrixExponent/Sphere/Debit/Legs.lean`
- `OAI/LinearAlgebra/MatrixExponent/Sphere/Print/Children/Traces.lean`
- `OAI/LinearAlgebra/MatrixMultiplication/Arithmetic/Programs.lean`
- `OAI/LinearAlgebra/MatrixMultiplication/Model.lean`
- `OAI/LinearAlgebra/SpectralBooks/Scaling.lean`

[SOURCES.tsv](SOURCES.tsv) records the upstream and included SHA-256 hashes of all selected modules.
