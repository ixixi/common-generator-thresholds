# FixedPointTheorems

These 5 Lean files come from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) at revision 770940ddf9878cf61952ed53d910b92bca841838. The files retain their original credits. See [LICENSE](LICENSE) for the MIT license from harfe.

[SOURCES.tsv](SOURCES.tsv) lists the SHA-256 hashes of the original files and of the copies in this directory.

The 5 files with different hashes contain adjustments for Lean 4.35.0. Each carries the original compatibility notice and a second notice for the Lean module port. The port adds module headers, public imports and exposed public sections.

These files incorporate the [compatibility patch from OpenAI Math](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/patches/fixed-point-theorems-lean4341.patch), with narrower imports and an explicit argument to `child_map_inj`. See the [OpenAI Math license](../OAI/LICENSE).
