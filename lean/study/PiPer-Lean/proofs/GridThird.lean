import Subgrid
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
namespace PaperLab.Grid
noncomputable section
open CompleteEight JointLocal.Atom

theorem row4 : profile (read (-5/8) (1/4) 0 0 (1/2)) 2 two 4 := by
  apply thirdRow (-5/8) (1/4) 0 0 (1/2) 4 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row6 : profile (read (-3/4) (1/4) 0 0 (1/2)) 2 two 6 := by
  apply thirdRow (-3/4) (1/4) 0 0 (1/2) 6 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row20 : profile (read (-5/8) (1/8) (1/8) 0 (1/2)) 2 two 20 := by
  apply thirdRow (-5/8) (1/8) (1/8) 0 (1/2) 20 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row22 : profile (read (-3/4) (1/8) (1/8) 0 (1/2)) 2 two 22 := by
  apply thirdRow (-3/4) (1/8) (1/8) 0 (1/2) 22 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row52 : profile (read (-5/8) (1/8) (1/16) (1/16) (1/2)) 2 two 52 := by
  apply thirdRow (-5/8) (1/8) (1/16) (1/16) (1/2) 52 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row54 : profile (read (-3/4) (1/8) (1/16) (1/16) (1/2)) 2 two 54 := by
  apply thirdRow (-3/4) (1/8) (1/16) (1/16) (1/2) 54 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

end
end PaperLab.Grid
