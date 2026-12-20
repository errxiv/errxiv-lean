import Subgrid
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
namespace PaperLab.Grid
noncomputable section
open CompleteEight JointLocal.Atom

theorem row82 : profile (read 1 0 0 0 (1/2)) 1 one 82 := by
  apply firstRow 1 0 0 0 (1/2) 82 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row87 : profile (read 0 1 0 0 (1/2)) 1 one 87 := by
  apply firstRow 0 1 0 0 (1/2) 87 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row90 : profile (read 1 0 0 0 (3/4)) 1 one 90 := by
  apply firstRow 1 0 0 0 (3/4) 90 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row95 : profile (read 0 1 0 0 (3/4)) 1 one 95 := by
  apply firstRow 0 1 0 0 (3/4) 95 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row114 : profile (read (3/2) (1/2) 0 0 (1/2)) 1 one 114 := by
  apply firstRow (3/2) (1/2) 0 0 (1/2) 114 (by norm_num) 1 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row119 : profile (read (1/2) (1/2) 0 0 (1/2)) 1 one 119 := by
  apply firstRow (1/2) (1/2) 0 0 (1/2) 119 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row122 : profile (read (3/2) (1/2) 0 0 (3/4)) 1 one 122 := by
  apply firstRow (3/2) (1/2) 0 0 (3/4) 122 (by norm_num) 1 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row127 : profile (read (1/2) (1/2) 0 0 (3/4)) 1 one 127 := by
  apply firstRow (1/2) (1/2) 0 0 (3/4) 127 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row247 : profile (read 1 1 0 0 (1/2)) 1 one 247 := by
  apply firstRow 1 1 0 0 (1/2) 247 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row255 : profile (read 1 1 0 0 (3/4)) 1 one 255 := by
  apply firstRow 1 1 0 0 (3/4) 255 (by norm_num) 0 (by intro i;fin_cases i <;> norm_num [vector,J,abs_div])
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

end
end PaperLab.Grid
