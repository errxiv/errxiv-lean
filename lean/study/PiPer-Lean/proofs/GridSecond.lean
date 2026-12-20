import Subgrid
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
namespace PaperLab.Grid
noncomputable section
open CompleteEight JointLocal.Atom

theorem row0 : profile (read (8/5) (1/2) 0 0 (1/2)) 2 one 0 := by
  apply secondRow (8/5) (1/2) 0 0 (1/2) 0 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row2 : profile (read (3/2) (1/2) 0 0 (1/2)) 2 one 2 := by
  apply secondRow (3/2) (1/2) 0 0 (1/2) 2 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row7 : profile (read 1 (1/2) 0 0 (1/2)) 2 one 7 := by
  apply secondRow 1 (1/2) 0 0 (1/2) 7 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row8 : profile (read (8/5) (1/2) 0 0 (3/4)) 2 one 8 := by
  apply secondRow (8/5) (1/2) 0 0 (3/4) 8 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row10 : profile (read (3/2) (1/2) 0 0 (3/4)) 2 one 10 := by
  apply secondRow (3/2) (1/2) 0 0 (3/4) 10 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row15 : profile (read 1 (1/2) 0 0 (3/4)) 2 one 15 := by
  apply secondRow 1 (1/2) 0 0 (3/4) 15 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row16 : profile (read (8/5) (1/4) (1/4) 0 (1/2)) 2 one 16 := by
  apply secondRow (8/5) (1/4) (1/4) 0 (1/2) 16 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row18 : profile (read (3/2) (1/4) (1/4) 0 (1/2)) 2 one 18 := by
  apply secondRow (3/2) (1/4) (1/4) 0 (1/2) 18 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row23 : profile (read 1 (1/4) (1/4) 0 (1/2)) 2 one 23 := by
  apply secondRow 1 (1/4) (1/4) 0 (1/2) 23 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row24 : profile (read (8/5) (1/4) (1/4) 0 (3/4)) 2 one 24 := by
  apply secondRow (8/5) (1/4) (1/4) 0 (3/4) 24 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row26 : profile (read (3/2) (1/4) (1/4) 0 (3/4)) 2 one 26 := by
  apply secondRow (3/2) (1/4) (1/4) 0 (3/4) 26 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row31 : profile (read 1 (1/4) (1/4) 0 (3/4)) 2 one 31 := by
  apply secondRow 1 (1/4) (1/4) 0 (3/4) 31 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row48 : profile (read (8/5) (1/4) (1/8) (1/8) (1/2)) 2 one 48 := by
  apply secondRow (8/5) (1/4) (1/8) (1/8) (1/2) 48 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row50 : profile (read (3/2) (1/4) (1/8) (1/8) (1/2)) 2 one 50 := by
  apply secondRow (3/2) (1/4) (1/8) (1/8) (1/2) 50 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row55 : profile (read 1 (1/4) (1/8) (1/8) (1/2)) 2 one 55 := by
  apply secondRow 1 (1/4) (1/8) (1/8) (1/2) 55 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row56 : profile (read (8/5) (1/4) (1/8) (1/8) (3/4)) 2 one 56 := by
  apply secondRow (8/5) (1/4) (1/8) (1/8) (3/4) 56 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row58 : profile (read (3/2) (1/4) (1/8) (1/8) (3/4)) 2 one 58 := by
  apply secondRow (3/2) (1/4) (1/8) (1/8) (3/4) 58 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

theorem row63 : profile (read 1 (1/4) (1/8) (1/8) (3/4)) 2 one 63 := by
  apply secondRow 1 (1/4) (1/8) (1/8) (3/4) 63 (by norm_num)
  all_goals try rw [counted]
  all_goals norm_num [abs_div,massTail,yes,input,num,Nat.testBit,Nat.shiftRight_eq_div_pow,vector,J]

end
end PaperLab.Grid
