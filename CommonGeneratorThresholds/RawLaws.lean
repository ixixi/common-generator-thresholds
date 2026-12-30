import CommonGeneratorThresholds.RawCompact
import CommonGeneratorThresholds.RawNormalize
import CommonGeneratorThresholds.RawDual
import CommonGeneratorThresholds.RawGraph
import CommonGeneratorThresholds.RawCopositive
import CommonGeneratorThresholds.RawOrdered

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
