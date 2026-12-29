# Source of the dependency

The local package in this directory contains unmodified Lean sources,
toolchain and Lake configuration from
[Invariant Tensor Rank, commit c514cbc](https://github.com/ixixi/invariant-tensor-rank/tree/c514cbc690f52348b7eb5829a9b6792c8b4e13e4)
by Yuri Odagiri. Run the following from the project root to verify the
pinned files.

    (cd vendor/invariant-tensor-rank && sha256sum -c ../SHA256SUMS)
