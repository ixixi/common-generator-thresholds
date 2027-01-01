# Selected modules from OpenAI Math

The files under `OAI/` come from the [Lean library of OpenAI Math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), commit `0364b3e06d1c3b91010358658966a9ae79491f15`. The upstream [Apache License 2.0](LICENSE) is included. The original library uses Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The selected modules are used here with Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The separate FixedPointTheorems dependency is from [Harfe's repository](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838). Its sources and license are distributed separately.

## Changes for CGT

For the Palomar comparison, all 656 included files have been ported to the Lean module system. Each carries a notice. The port adds module headers, public imports and exposed public sections. Two files also import private declarations from three modules for the existing `open private` commands.

Files with private helpers use Lean's local `backward.privateInPublic` option so public declarations can refer to the original private names. The corresponding visibility warnings are disabled in those files. Modules using `Finset.sum_div` import `Mathlib.Algebra.BigOperators.Field` directly. In [TableMotion](OAI/LinearAlgebra/MatrixExponent/Sphere/TableMotion.lean), three applications of `poles_split` give the constant multiplicity function explicitly. These adjustments preserve the mathematical statements.

The following nine files also contain the earlier Lean 4.35 compatibility changes in [the paper revision](https://github.com/ixixi/common-generator-thresholds/tree/c1be71cdf32ba4a67ef93e515c6dddb7a4ebfb3a/vendor/OAI).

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
