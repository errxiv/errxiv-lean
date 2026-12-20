import PlaneBase
open Set Metric Nets
open scoped Pointwise
namespace PaperLab.Plane
noncomputable section

theorem rotate (x : ℂ) (h : x ∈ closedBall (0:ℂ) 1) :
    ∃ u v : ℝ, u^2+v^2=1 ∧ |dot u v x| ≤ a ∧ |dot v (-u) x| ≤ a := by
  by_cases n : x = 0
  · refine ⟨1,0,by norm_num,?_,?_⟩ <;> simpa [n] using pos.le
  let u := a*(x.re-x.im)/‖x‖
  let v := a*(x.re+x.im)/‖x‖
  have nz := (norm_pos_iff.mpr n).ne'
  have e := length x
  have l : a*‖x‖ ≤ a := mul_le_of_le_one_right pos.le (by simpa [mem_closedBall] using h)
  have c : u^2+v^2=1 := by
    unfold u v
    rw [div_pow,div_pow,mul_pow,mul_pow,sqA,← add_div,div_eq_iff (pow_ne_zero _ nz)]
    linarith
  have w : dot u v x = a*‖x‖ := by
    rw [dotVal]
    unfold u v
    field_simp
    nlinarith only [congrArg (fun t => a*t) e]
  have w' : dot v (-u) x = a*‖x‖ := by
    rw [dotVal]
    unfold u v
    field_simp
    nlinarith only [congrArg (fun t => a*t) e]
  refine ⟨u,v,c,?_,?_⟩ <;> simp only [w,w',abs_of_nonneg (mul_nonneg pos.le (norm_nonneg x)),l]

theorem uniqueAxis (u v : ℝ) (unit : u^2+v^2=1) (x : ℂ)
    (h : x ∈ closedBall (0:ℂ) 1) (f : a < |dot u v x|) : |dot v (-u) x| ≤ a := by
  have b : (dot u v x)^2 + (dot v (-u) x)^2 ≤ 1 := by
    rw [dotVal,dotVal,show (u*x.re + v*x.im)^2+(v*x.re+-u*x.im)^2 =
      (u^2+v^2)*(x.re^2+x.im^2) by ring, unit,one_mul]
    exact (inBall x).mp h
  by_contra! k
  have lo : a^2 < |dot u v x|^2 := by nlinarith [pos]
  have hi : a^2 < |dot v (-u) x|^2 := by nlinarith [pos]
  rw [sq_abs] at lo hi
  linarith [sqA]

theorem four {s : Finset ℂ} {r : ℝ} (hr : a < r) (f : contained s r)
    (hs : (s:Set ℂ) ⊆ closedBall 0 1) : 5 ≤ s.card := by
  classical
  have p := pos.trans hr
  obtain ⟨x,hx,_⟩ := achieves p f 1 0 (by norm_num)
  obtain ⟨u,v,e,l,m⟩ := rotate x (hs hx)
  obtain ⟨b,hb,B⟩ := achieves p f u v e
  obtain ⟨c,hc,C⟩ := achieves p f (-u) (-v) (by nlinarith)
  obtain ⟨d,hd,D⟩ := achieves p f v (-u) (by nlinarith)
  obtain ⟨t,ht,T⟩ := achieves p f (-v) u (by nlinarith)
  have b1 : a < dot u v b := hr.trans_le B
  have c1 : dot u v c < -a := by rw [dotVal];linarith
  have d1 : a < dot v (-u) d := hr.trans_le D
  have t1 : dot v (-u) t < -a := by rw [dotVal];linarith
  have q1 := abs_le.mp l
  have q2 := abs_le.mp m
  have q3 := abs_le.mp (uniqueAxis u v e b (hs hb) (b1.trans_le (le_abs_self _)))
  have q4 := abs_le.mp (uniqueAxis u v e c (hs hc)
    (lt_of_lt_of_le (by linarith only [c1] : a < -dot u v c) (neg_le_abs _)))
  have xb : x ≠ b := by rintro rfl;linarith
  have xc : x ≠ c := by rintro rfl;linarith
  have xd : x ≠ d := by rintro rfl;linarith
  have xt : x ≠ t := by rintro rfl;linarith
  have bc : b ≠ c := by rintro rfl;linarith [pos]
  have bd : b ≠ d := by rintro rfl;linarith
  have bt : b ≠ t := by rintro rfl;linarith
  have cd : c ≠ d := by rintro rfl;linarith
  have ct : c ≠ t := by rintro rfl;linarith
  have dt : d ≠ t := by rintro rfl;linarith [pos]
  have sub : ({x,b,c,d,t} : Finset ℂ) ⊆ s := by
    simp [Finset.insert_subset_iff,hx,hb,hc,hd,ht]
  have n := Finset.card_le_card sub
  simpa [xb,xc,xd,xt,bc,bd,bt,cd,ct,dt] using n

theorem upper {ε : ℝ} (h : 1+a < ε) : ¬ statement ε := by
  rintro ⟨s,i,_,d,n⟩
  have p : 1 < ε := by linarith [pos]
  have five := four (show a < ε-1 by linarith) ((reverseScale s p).mp d) i
  rw [dimension] at n
  have hh : (5:ℝ) ≤ s.card := by exact_mod_cast five
  exact (not_lt.mpr hh) (n.trans_lt (budget h))

end
end PaperLab.Plane
