import GradCases
import MetricCases
import PivotProfiles
import SharedRecovery
namespace CheckProfiles
theorem check0_0000 : GradCases.realizes false false false false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0001 : ¬ GradCases.realizes false false false true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0010 : GradCases.realizes true false false false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0011 : ¬ GradCases.realizes true false false true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0100 : ¬ GradCases.realizes false false true false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0101 : ¬ GradCases.realizes false false true true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0110 : ¬ GradCases.realizes true false true false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_0111 : ¬ GradCases.realizes true false true true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1000 : GradCases.realizes false true false false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1001 : ¬ GradCases.realizes false true false true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1010 : ¬ GradCases.realizes true true false false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1011 : ¬ GradCases.realizes true true false true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1100 : GradCases.realizes false true true false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1101 : ¬ GradCases.realizes false true true true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1110 : ¬ GradCases.realizes true true true false := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check0_1111 : GradCases.realizes true true true true := by
  rw [GradCases.exactly]
  unfold GradCases.consistent
  decide
theorem check1_000 : MetricCases.realizes false false false := by
  rw [MetricCases.exactly]
  decide
theorem check1_001 : ¬ MetricCases.realizes false false true := by
  rw [MetricCases.exactly]
  decide
theorem check1_010 : MetricCases.realizes false true false := by
  rw [MetricCases.exactly]
  decide
theorem check1_011 : ¬ MetricCases.realizes false true true := by
  rw [MetricCases.exactly]
  decide
theorem check1_100 : MetricCases.realizes true false false := by
  rw [MetricCases.exactly]
  decide
theorem check1_101 : ¬ MetricCases.realizes true false true := by
  rw [MetricCases.exactly]
  decide
theorem check1_110 : ¬ MetricCases.realizes true true false := by
  rw [MetricCases.exactly]
  decide
theorem check1_111 : MetricCases.realizes true true true := by
  rw [MetricCases.exactly]
  decide
theorem check2_000 : PivotCases.realizes false false false := by
  rw [PivotCases.exactly]
  decide
theorem check2_001 : ¬ PivotCases.realizes false false true := by
  rw [PivotCases.exactly]
  decide
theorem check2_010 : PivotCases.realizes false true false := by
  rw [PivotCases.exactly]
  decide
theorem check2_011 : PivotCases.realizes false true true := by
  rw [PivotCases.exactly]
  decide
theorem check2_100 : PivotCases.realizes true false false := by
  rw [PivotCases.exactly]
  decide
theorem check2_101 : ¬ PivotCases.realizes true false true := by
  rw [PivotCases.exactly]
  decide
theorem check2_110 : ¬ PivotCases.realizes true true false := by
  rw [PivotCases.exactly]
  decide
theorem check2_111 : PivotCases.realizes true true true := by
  rw [PivotCases.exactly]
  decide
theorem check3_0000 : GaugeModel.realizes false false false false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0001 : GaugeModel.realizes false false false true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0010 : ¬ GaugeModel.realizes false false true false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0011 : GaugeModel.realizes false false true true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0100 : ¬ GaugeModel.realizes false true false false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0101 : GaugeModel.realizes false true false true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0110 : ¬ GaugeModel.realizes false true true false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_0111 : GaugeModel.realizes false true true true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1000 : ¬ GaugeModel.realizes true false false false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1001 : ¬ GaugeModel.realizes true false false true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1010 : ¬ GaugeModel.realizes true false true false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1011 : ¬ GaugeModel.realizes true false true true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1100 : ¬ GaugeModel.realizes true true false false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1101 : ¬ GaugeModel.realizes true true false true := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1110 : ¬ GaugeModel.realizes true true true false := by
  rw [GaugeModel.exactly]
  decide
theorem check3_1111 : GaugeModel.realizes true true true true := by
  rw [GaugeModel.exactly]
  decide
end CheckProfiles
