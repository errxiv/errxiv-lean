/- Source: ToT policy-gradient paper (P125), PDF p.6, Algorithm 1, line 6: on an even
   epoch update the controller policy, otherwise the prompter policy, "update the
   selected policy only, fix the other".  Scope: that schedule, with the state abstracted
   to two components and the updates to two independent functions f and g (REINFORCE,
   rewards and the training set are abstracted away).  Core Nat only, no imports. -/

namespace TreePolicy

/-- Trainable state: controller policy and prompter policy. -/
structure TwoPolicy (C P : Type) where
  controller : C
  prompter : P

/-- Line 6: even epochs apply f to the controller, odd epochs apply g to the prompter. -/
def epochStep {C P : Type} (f : C → C) (g : P → P) (epoch : Nat)
    (s : TwoPolicy C P) : TwoPolicy C P :=
  if epoch % 2 = 0 then
    TwoPolicy.mk (f s.controller) s.prompter
  else
    TwoPolicy.mk s.controller (g s.prompter)

/-- Run n consecutive epochs starting at epoch `start`. -/
def runEpochs {C P : Type} (f : C → C) (g : P → P) :
    Nat → Nat → TwoPolicy C P → TwoPolicy C P
  | 0, _, s => s
  | n + 1, start, s => runEpochs f g n (start + 1) (epochStep f g start s)

/-- Over any two adjacent epochs each component is updated exactly once by its own
    update function, regardless of the parity of the starting epoch. -/
theorem two_adjacent_epochs_update_each_once {C P : Type} (f : C → C) (g : P → P)
    (start : Nat) (s : TwoPolicy C P) :
    runEpochs f g 2 start s = TwoPolicy.mk (f s.controller) (g s.prompter) := by
  have htwo : runEpochs f g 2 start s
      = epochStep f g (start + 1) (epochStep f g start s) := rfl
  rw [htwo]
  by_cases h : start % 2 = 0
  · have h1 : ¬ ((start + 1) % 2 = 0) := by omega
    simp [epochStep, h, h1]
  · have h1 : (start + 1) % 2 = 0 := by omega
    simp [epochStep, h, h1]

end TreePolicy
