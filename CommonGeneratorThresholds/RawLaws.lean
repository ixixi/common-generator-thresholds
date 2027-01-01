module

public import CommonGeneratorThresholds.RawCompact
public import CommonGeneratorThresholds.RawNormalize
public import CommonGeneratorThresholds.RawDual
public import CommonGeneratorThresholds.RawGraph
public import CommonGeneratorThresholds.RawCopositive
public import CommonGeneratorThresholds.RawOrdered

@[expose] public section

namespace CommonGeneratorThresholds

/-- The seven spectral statements used in the threshold comparisons, for
rational tensors. No spectral hypothesis is required at this point. -/
theorem zhou_laws : ZhouLaws where
  compact := raw_compact
  dual := raw_dual
  normalize := raw_normalize
  graph := raw_graph
  grouping := raw_grouping
  copositive := raw_copositive
  ordered := raw_ordered

end CommonGeneratorThresholds
