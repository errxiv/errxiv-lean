import Subgrid
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
namespace PaperLab.Grid
noncomputable section
open CompleteEight JointLocal.Atom

theorem row0 : profile (read (8/5) (1/2) 0 0 (1/2)) 2 one 0 := by
  apply secondRow (8/5) (1/2) 0 0 (1/2) 0 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row4 : profile (read (-5/8) (1/4) 0 0 (1/2)) 2 two 4 := by
  apply thirdRow (-5/8) (1/4) 0 0 (1/2) 4 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row82 : profile (read 1 0 0 0 (1/2)) 1 one 82 := by
  apply firstRow 1 0 0 0 (1/2) 82 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

end
end PaperLab.Grid
