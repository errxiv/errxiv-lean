namespace Autoformalize

-- P345 第 6 页 §4.4：人工检查 Codex 对 MATH 随机 150 题（algebra/number_theory/intermediate_algebra 各 50）的自动形式化。
-- 计数单位为“题”，成功 38 题、失败 112 题；原文报告成功率 25.3%（按千分比截断）。
def inspectedProblems : Nat := 150
def perfectlyTranslated : Nat := 38
def failedTranslations : Nat := 112

theorem codexPerfectFormalizationCountAndRate :
    perfectlyTranslated + failedTranslations = inspectedProblems ∧
    perfectlyTranslated * 1000 / inspectedProblems = 253 ∧
    perfectlyTranslated * 100 < inspectedProblems * 26 ∧
    inspectedProblems * 25 < perfectlyTranslated * 100 := by
  decide

end Autoformalize
