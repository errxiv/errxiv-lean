namespace TranslationPrompt

-- P421 第 3 页 Table 1：英文模板语言、不加换行(w/o)列，Wiki Ablation 上 6 个语向平均 COMET。
-- 数值按百分之一 COMET 分缩放为 Int（如 38.78 记为 3878），COMET 越高越好，可为负。
def templateAwoBreak : Int := 3878
def templateBwoBreak : Int := -8862
def templateCwoBreak : Int := -8763
def templateDwoBreak : Int := -11380
def templateEwoBreak : Int := 2081
def templateFwoBreak : Int := -2714

-- 原文结论：仅标注源/目标语言名的模板 A（英文）总体最好；此处核验它严格优于同列其余五个模板。
theorem englishTemplateABeatsAllOtherTemplates :
    templateAwoBreak > templateBwoBreak ∧
    templateAwoBreak > templateCwoBreak ∧
    templateAwoBreak > templateDwoBreak ∧
    templateAwoBreak > templateEwoBreak ∧
    templateAwoBreak > templateFwoBreak ∧
    templateAwoBreak - templateEwoBreak = 1797 := by
  decide

end TranslationPrompt
