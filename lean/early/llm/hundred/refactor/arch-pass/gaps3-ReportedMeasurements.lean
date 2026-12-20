import Mathlib.Tactic.NormNum
import PaperTables

-- MultiEval.lean
/- Source: MultiEval (P438), PDF p.3, Table 1, the four Machine Translation rows:
   FLoRes-200 HRL/LRL under XXX->Eng and Eng->XXX, metric ChrF++, column ChatGPT.
   Values are kept as integers in hundredths of a point (58.64 -> 5864).
   Scope: the two within-direction resource gaps and their comparison; nothing about
   the reference columns or about sampling error. -/

namespace MultiEval

/-- ChatGPT ChrF++ on FLoRes-200 HRL, direction XXX->Eng: 58.64. -/
def xxxEngHRL : ℕ := 5864

/-- ChatGPT ChrF++ on FLoRes-200 LRL, direction XXX->Eng: 27.75. -/
def xxxEngLRL : ℕ := 2775

/-- ChatGPT ChrF++ on FLoRes-200 HRL, direction Eng->XXX: 51.12. -/
def engXxxHRL : ℕ := 5112

/-- ChatGPT ChrF++ on FLoRes-200 LRL, direction Eng->XXX: 21.57. -/
def engXxxLRL : ℕ := 2157

/-- The HRL-minus-LRL gap is 3089 hundredths for XXX->Eng and 2955 for Eng->XXX,
    and the first gap exceeds the second by 134 hundredths. -/
theorem flores_resource_gaps :
    xxxEngHRL - xxxEngLRL = 3089
      ∧ engXxxHRL - engXxxLRL = 2955
      ∧ (xxxEngHRL - xxxEngLRL) - (engXxxHRL - engXxxLRL) = 134 := by
  simp [engXxxHRL, engXxxLRL, xxxEngHRL, xxxEngLRL]

end MultiEval

-- SentimentUnit.lean
/- Source: "Generating Reviews and Discovering Sentiment" (P139), PDF p.4, Table 2 (IMDB
   sentiment classification, ERROR column): NB-SVM trigram 8.13%, sentiment unit 7.70%,
   byte mLSTM full representation 7.12%.  Values are integers in hundredths of a percent.
   Scope: the single-unit gain over NB-SVM and the small extra gain from using all units. -/
/- Reported IMDB error of NB-SVM trigram: 8.13%. -/
/- Reported IMDB error of the single sentiment unit: 7.70%. -/
/- Reported IMDB error of the full 4096-unit representation: 7.12%. -/
/- The single unit reduces error by 43 hundredths versus NB-SVM trigram, and the full
    representation adds only 58 hundredths more. -/


measured_fact SentimentUnit.unit_versus_full_representation
  (nbSvm, sentimentUnit, fullRepresentation) :=
  (813, 770, 712) verifies
    nbSvm - sentimentUnit = 43
      ∧ sentimentUnit - fullRepresentation = 58

-- ErnieCorpus.lean
-- ERNIE 3.0 论文印刷页 6 的表 1：Web 语料 314.7B tokens、Search 语料 42.4B tokens。
-- 统一取 0.1B = 1e8 tokens 为整数单位，故两者合计为 3571 个单位，即 357.1B tokens。
measured_fact ErnieCorpus.webAndSearchCorpusTotal
  (web, search) :=
  (3147, 424) verifies
    web + search = 3571

-- ChatTraining.lean
-- DeepSpeed-Chat 论文印刷页 2 的表 1（表题为单节点 8x A100 的训练时间与对应近似费用）：8x A100-80GB 行上 OPT-13B 为 9 小时 / 约 $290，OPT-30B 为 18 小时 / 约 $580。
-- 同一硬件行内比较，时间以 0.1 小时为整数单位、费用以美元整数计；差值为派生量：90 个 0.1 小时（即 9 小时）与 290 美元。
measured_fact ChatTraining.opt30bMinusOpt13bReportedTimeAndCost
  (model13TrainingTenthHours, model30TrainingTenthHours, model13CostUSD, model30CostUSD) :=
  (90, 180, 290, 580) verifies
    model30TrainingTenthHours - model13TrainingTenthHours = 90 ∧
      model30CostUSD - model13CostUSD = 290

-- ToolCorpus.lean
-- ToolAlpaca 论文印刷页 5 的表 1：总实例 3938 条，其中单函数调用 2512 条、多函数调用 1426 条，单位统一为“条实例”。
-- 两类之和等于总数 3938，两类之差为 1086 条（由报告数直接相减得到）。
measured_fact ToolCorpus.callKindInstanceCounts
  (singleFunctionCall, multipleFunctionCall, total) :=
  (2512, 1426, 3938) verifies
    singleFunctionCall + multipleFunctionCall = total ∧
      singleFunctionCall - multipleFunctionCall = 1086

-- RecInstructions.lean
-- P223 物理页5 表2：细粒度指令 252,730 条 = 偏好描述 151,638 + 决策意图 101,092。
-- 粗粒度模板 39 条 = 偏好类 17 + 意图类 9 + 组合类 13；单位均为“条指令”，不是词数（平均长度另为 23.5/41.4 词）。
measured_fact RecInstructions.instruction_counts_match_table2
  (fineGrainedPreferenceInstructions, fineGrainedIntentionInstructions,
    fineGrainedTotalInstructions, coarsePreferenceTemplates, coarseIntentionTemplates,
    coarseCombinedTemplates, coarseTotalTemplates) :=
  (151638, 101092, 252730, 17, 9, 13, 39) verifies
    fineGrainedPreferenceInstructions + fineGrainedIntentionInstructions
      = fineGrainedTotalInstructions
    ∧ coarsePreferenceTemplates + coarseIntentionTemplates + coarseCombinedTemplates
      = coarseTotalTemplates

-- DataStock.lean
-- “Will we run out of data?” 论文印刷页 2 的表 1：单位为 T = 1e12 tokens（cl100k_base 计），indexed web 中位数 510T、95% CI [130T, 2100T]；whole web 中位数 3100T、95% CI [1900T, 5200T]。
-- 保留区间含义：各自中位数落在自身 CI 内，且两个 CI 相互重叠，即 whole web 下界 1900T ≤ indexed web 上界 2100T。
measured_fact DataStock.stockMediansInIntervalsAndIntervalsOverlap
  (indexedMedian, indexedLower, indexedUpper, wholeMedian, wholeLower, wholeUpper) :=
  (510, 130, 2100, 3100, 1900, 5200) verifies
    indexedLower ≤ indexedMedian ∧
      indexedMedian ≤ indexedUpper ∧
      wholeLower ≤ wholeMedian ∧
      wholeMedian ≤ wholeUpper ∧
      wholeLower ≤ indexedUpper

-- NewsSummaries.lean
-- P216 第 6 页 Table 3：多数投票下被判为“最佳摘要”的比例，单位为整数百分点（越高越好）。
-- CNN/DM 风格列 BRIO 36、T0 8、GPT3-D2 58；BBC(XSum) 风格列 BRIO 20、T0 30、GPT3-D2 57。
-- 原文称 GPT3-D2 领先次优模型至少 20 个百分点；此处同时确认两数据集的次优模型身份。
measured_fact NewsSummaries.gpt3D2LeadsRunnerUpByAtLeastTwentyPoints
  (cnnBrio, cnnT0, cnnGpt3D2, bbcBrio, bbcT0, bbcGpt3D2) :=
  (36, 8, 58, 20, 30, 57) verifies
    cnnBrio > cnnT0 ∧
    bbcT0 > bbcBrio ∧
    cnnGpt3D2 - cnnBrio ≥ 20 ∧
    bbcGpt3D2 - bbcT0 ≥ 20

-- TranslationPrompt.lean
-- P421 第 3 页 Table 1：英文模板语言、不加换行(w/o)列，Wiki Ablation 上 6 个语向平均 COMET。
-- 数值按百分之一 COMET 分缩放为 Int（如 38.78 记为 3878），COMET 越高越好，可为负。
-- 原文结论：仅标注源/目标语言名的模板 A（英文）总体最好；此处核验它严格优于同列其余五个模板。
measured_fact TranslationPrompt.englishTemplateABeatsAllOtherTemplates
  (awo, bwo, cwo, dwo, ewo, fwo) :=
  ((3878 : Int), (-8862 : Int), (-8763 : Int), (-11380 : Int), (2081 : Int), (-2714 : Int)) verifies
    awo > bwo ∧
    awo > cwo ∧
    awo > dwo ∧
    awo > ewo ∧
    awo > fwo ∧
    awo - ewo = 1797

-- HierCode.lean
-- P314 第 5 页 Table I：RoboCodeGen（37 道函数生成题）单元测试通过率，单位整数百分点。
-- GPT-3 6.7B: Flat 3 / Hier 5；GPT-3 175B: 68 / 84；Codex cushman: 54 / 57；Codex davinci: 81 / 95。
-- 原文“Hierarchical performs better across the board”：逐模型严格更高，提升为 2、16、3、14 共 35 个百分点。
-- 均值 8.75 个百分点用四倍等式表述（875 为百分之一百分点单位），避免 Nat 除法截断。
measured_fact HierCode.hierarchicalBeatsFlatOnEveryModel
  (flat, hierarchical) :=
  ([3, 68, 54, 81], [5, 84, 57, 95]) verifies
    (List.zip flat hierarchical).all (fun p => p.1 < p.2) = true ∧
    hierarchical.sum - flat.sum = 35 ∧
    (hierarchical.sum - flat.sum) * 100 = 4 * 875

-- Autoformalize.lean
-- P345 第 6 页 §4.4：人工检查 Codex 对 MATH 随机 150 题（algebra/number_theory/intermediate_algebra 各 50）的自动形式化。
-- 计数单位为“题”，成功 38 题、失败 112 题；原文报告成功率 25.3%（按千分比截断）。
measured_fact Autoformalize.codexPerfectFormalizationCountAndRate
  (inspectedProblems, perfectlyTranslated, failedTranslations) :=
  (150, 38, 112) verifies
    perfectlyTranslated + failedTranslations = inspectedProblems ∧
    perfectlyTranslated * 1000 / inspectedProblems = 253 ∧
    perfectlyTranslated * 100 < inspectedProblems * 26 ∧
    inspectedProblems * 25 < perfectlyTranslated * 100

-- UncertainTree.lean
-- P497 第 3 页 Table 1：Game of 24（LLaMA-2-70B，测试索引 901–1000）成功率，按千分比记为 Nat（37% = 370）。
-- ToT b=1 为 370、TouT b=1 为 420；ToT b=5 为 560、TouT b=5 为 650；CoT-SC 为 72。
-- 同一宽度限制 b 下 TouT 均优于 ToT（差 5.0 与 9.0 个百分点），且两者都远高于非树式 CoT-SC。
measured_fact UncertainTree.toutImprovesOverTotAtBothBreadthLimits
  (totBreadthOne, toutBreadthOne, totBreadthFive, toutBreadthFive, cotSelfConsistency) :=
  (370, 420, 560, 650, 72) verifies
    toutBreadthOne - totBreadthOne = 50 ∧
    toutBreadthFive - totBreadthFive = 90 ∧
    toutBreadthOne > cotSelfConsistency ∧
    toutBreadthFive > toutBreadthOne

-- RecommendationRank.lean
-- P437 第 7 页 Table 2：随机检索候选（含真值物品）上的 NDCG@k，按百分之一百分点缩放为 Nat（18.28 → 1828）。
-- 数据集 ML-1M，zero-shot LLM 排序三种提示策略：Sequential、Recency-Focused、In-Context Learning。
-- 对应 Observation 1：在 ML-1M 上两种专门提示在 k=1,5,10,20 四个截断处均严格优于默认顺序提示。
measured_fact RecommendationRank.designedPromptingsBeatSequentialOnMl1m
  (sequential, recencyFocused, inContext) :=
  ([1828, 3635, 4285, 4902], [1957, 3773, 4423, 5001], [2177, 3959, 4583, 5162]) verifies
    (List.zip sequential recencyFocused).all (fun p => p.1 < p.2) = true ∧
    (List.zip sequential inContext).all (fun p => p.1 < p.2) = true ∧
    inContext.head! - sequential.head! = 349

-- HallucinationEval.lean
-- P119 第 6 页：Table 2 为“诱发”幻觉率（open domain，越低越好），Table 3 为“识别”幻觉的准确率（摘要任务，越高越好）。
-- 两表指标不同不可混用；均按百分之一百分点缩放为 Nat：ChatGPT 47.19% 与 58.53%，Alpaca 7B 65.65% 与 20.63%。
-- ChatGPT 诱发幻觉更少且识别更准；其摘要识别 58.53% 仅略高于 50% 随机基线（不足 10 个百分点）。
measured_fact HallucinationEval.chatgptBothInducesLessAndRecognizesBetter
  (chatgptOpenDomainHallucinationRate, chatgptSummarizationRecognitionAccuracy,
    alpaca7bOpenDomainHallucinationRate, alpaca7bSummarizationRecognitionAccuracy) :=
  (4719, 5853, 6565, 2063) verifies
    chatgptOpenDomainHallucinationRate < alpaca7bOpenDomainHallucinationRate ∧
    chatgptSummarizationRecognitionAccuracy > alpaca7bSummarizationRecognitionAccuracy ∧
    chatgptSummarizationRecognitionAccuracy > 5000 ∧
    chatgptSummarizationRecognitionAccuracy - 5000 < 1000

-- GlmQuant.lean
-- GLM-130B 论文印刷页 7 的表 2（左）：同一 GLM-130B、同一基准，MMLU acc（越高越好）FP16 44.75、INT4 44.80；LAMBADA acc FP16 80.21、INT4 79.47。
-- 以 0.01 个百分点为整数单位：MMLU 上 INT4 比 FP16 高 5 个单位（0.05 点），LAMBADA 上低 74 个单位（0.74 点），均为派生差值。
measured_fact GlmQuant.int4VersusFp16AccuracyGaps
  (mmluFp16, mmluInt4, lambadaFp16, lambadaInt4) :=
  (4475, 4480, 8021, 7947) verifies
    mmluInt4 - mmluFp16 = 5 ∧
      lambadaFp16 - lambadaInt4 = 74

-- ChunkMemory.lean
-- PatrickStar 论文印刷页 9 的表 3：YARD 上 10B 模型选中 chunk size 288M、UTIL 94.47%；18B 模型选中 312M、UTIL 91.5%（单位沿用原文的 M 与百分点）。
-- 利用率以 0.01 个百分点为整数单位：18B 配置的 chunk 更大（288 < 312），而利用率更低（9150 < 9447），仅为两配置的报告值比较，不声称最优性。
measured_fact ChunkMemory.yardChunkSizeAndUtilizationComparison
  (chunkSize10, chunkSize18, util10InHundredthPercent, util18InHundredthPercent) :=
  (288, 312, 9447, 9150) verifies
    chunkSize10 < chunkSize18 ∧
      util18InHundredthPercent < util10InHundredthPercent

-- ReasoningSuite.lean
-- P276 第 18 页 Table 1：o1-preview 评测所用 NLI 数据集规模，单位为千条样本（433k 记为 433）。
-- MNLI 433k、ANLI 169k、QNLI 115k、MedNLI 14k、RadQNLI 10k；表未给具体训练/验证划分，故只断言规模关系。
-- MNLI 规模最大且超过其余四个之和；两个医学域数据集（MedNLI、RadQNLI）合计仅 24k，不足 QNLI 的四分之一。
measured_fact ReasoningSuite.mnliDominatesTheNliSuite
  (mnli, anli, qnli, medNli, radQnli) :=
  (433, 169, 115, 14, 10) verifies
    mnli > anli + qnli + medNli + radQnli ∧
    anli > qnli ∧
    medNli + radQnli = 24 ∧
    (medNli + radQnli) * 4 < qnli

-- ProcedurePrompts.lean
-- P371 第 6 页 Table 1：每数据集随机 200 个任务、3 名标注者平均的 Win/Tie/Lose 百分比（TIP 相对基线）。
-- 取同一列 Plan Accuracy 的 Win（越高越好），按百分之一百分点记为 Nat；WikiPlan 与 RecipePlan 分开比较。
-- 原文称四个维度胜率均超过 60%：此处核验 Plan Accuracy 列在两数据集全部六个基线上均 > 60%。
measured_fact ProcedurePrompts.tipPlanAccuracyWinAboveSixtyPercent
  (wikiplan, recipeplan) :=
  ([6199, 6229, 6119, 6173, 6041, 6148], [6366, 6290, 6211, 6238, 6230, 6285]) verifies
    wikiplan.all (fun w => 6000 < w) = true ∧
    recipeplan.all (fun w => 6000 < w) = true ∧
    wikiplan.minimum? = some 6041 ∧
    recipeplan.minimum? = some 6211

-- RecurrentWriter.lean
-- P372 第 6 页 Table 1：20 部不同体裁小说的成对人类比较，且原文声明不同比较组之间的结果不可互比。
-- 取 ~6000 词 Sci-fi 的 Coherent 维度（越高越好），按千分比记为 Nat：对 RE3 组 65.7 vs 28.5，对 DOC 组 59.3 vs 38.1。
-- 只在各基线自己那一组内核对：RecurrentGPT 在两组比较中均获胜，组内胜率差分别为 37.2 与 21.2 个百分点。
measured_fact RecurrentWriter.recurrentGptWinsCoherenceWithinEachComparison
  (re3Ours, re3Baseline, docOurs, docBaseline) :=
  (657, 285, 593, 381) verifies
    re3Ours > re3Baseline ∧
    re3Ours - re3Baseline = 372 ∧
    docOurs > docBaseline ∧
    docOurs - docBaseline = 212

-- ExpertAssistant.lean
-- P118 物理页15：ChatGPT3.5 在 30 个改写查询上，函数 93.3%、function usages 96.6%、running examples 43.3%、explanations 60%。
-- 单位统一为千分点（93.3% = 933‰）以便整数精确计算；两个分差为 usages−functions = 33‰（3.3 个百分点）与 explanations−examples = 167‰（16.7 个百分点）。
measured_fact ExpertAssistant.four_object_accuracy_gaps_on_thirty_variations
  (function, functionUsage, runningExample, explanation) :=
  (933, 966, 433, 600) verifies
    functionUsage - function = 33
    ∧ explanation - runningExample = 167
    ∧ runningExample < explanation
    ∧ explanation < function
    ∧ function < functionUsage

-- Interrogate.lean
-- P083 第 5 页 Table 1：少样本提示下各 F_LLM 的幻觉率，单位整数百分点（越低越好）。
-- Movies 子集 3000 条（IOU<80% 判为幻觉）、Books 子集 3000 条、GCI；同一模型跨数据集比较。
-- 幻觉率强烈依赖数据集：GPT3 在 Movies/Books 约 37–38% 而 GCI 为 0%；Llama-2 7B 在 Movies 比 Books 高 21 个百分点。
measured_fact Interrogate.hallucinationRateVariesAcrossDatasets
  (gpt3, llama2SevenB, llama2ThirteenB) :=
  ([37, 38, 0], [87, 66, 25], [72, 58, 60]) verifies
    gpt3[0]! = 37 ∧
    gpt3[2]! = 0 ∧
    gpt3[0]! - gpt3[2]! ≥ 30 ∧
    llama2SevenB[0]! - llama2SevenB[1]! = 21 ∧
    llama2ThirteenB[0]! < llama2SevenB[0]!

-- SyntheticRerank.lean
-- P439 第 3 页 Table 2：MiniLM 交叉编码重排器，零样本设置、MS MARCO DEV，指标 NDCG@10（越高越好）。
-- 按千分位缩放为 Nat：BM25 .234 → 234，人类回答微调 .155 → 155，ChatGPT 合成回答微调 .267 → 267。
-- 合成数据微调优于人类数据微调：差 112 个千分位单位（即 NDCG@10 提升 0.112），并超过 BM25；人类微调版反低于 BM25。
measured_fact SyntheticRerank.chatGptFinetuningBeatsHumanAndBm25
  (bm25, miniLmHuman, miniLmChatGpt) :=
  (234, 155, 267) verifies
    miniLmChatGpt - miniLmHuman = 112 ∧
    miniLmChatGpt > bm25 ∧
    miniLmHuman < bm25 ∧
    miniLmChatGpt - bm25 = 33

-- SelfPlanning.lean


-- 物理页 P170（正文 p.8）Table 2：HumanEval 上 Pass@10（%）为 Self-planning 76.3、Direct 75.0、Code CoT 68.6。
-- 整数单位取 0.1 个百分点，故同一 k=10 的差为 13 与 77，即 1.3 与 7.7 个百分点（Code CoT 低于 Direct）。
paired_gaps SelfPlanning.selfPlanningPassAt10GainOverDirectAndCodeCoT (763, 750, 13) (763, 686, 77)


-- PromptRanker.lean


-- 物理页 P243（正文 p.3）Table 1：NQ 数据集、BM25 检索、T0-3B 重排、ACC@20（%）：Null Prompt 73.1、Co-Prompt 75.0、Manual Prompt 75.7。
-- 整数单位为 0.1 个百分点：Co-Prompt 比 Null Prompt 高 19（1.9 个百分点），但仍比 Manual Prompt 低 7（0.7 个百分点）。
paired_gaps PromptRanker.coPromptVersusNullAndManualOnNqBm25Acc20 (750, 731, 19) (757, 750, 7)


-- ChineseInstructions.lean


-- 物理页 P326（正文 p.5）Table 2：同为 LLaMA-EXT 基座、同一 Score_w/o_others（宏平均，排除 math 与 code，取值 0–1）。
-- 以 0.001 分为整数单位：zh(alpaca-3.5&4)+sharegpt+belle-3.5 为 762、zh(alpaca-3.5&4)+sharegpt 为 670，数据量一档差 92（0.092）；
-- 同页语言分布对照 zh(alpaca-3.5&4) 679 与 en(alpaca-3.5&4) 659 差 20（0.020）。
paired_gaps ChineseInstructions.belleDataQuantityAndZhEnScoreGaps (762, 670, 92) (679, 659, 20)


-- AlpacaFarm.lean


-- 物理页 P052（正文 p.9）Table 2：胜率均以 Davinci003 为对手，单位 %，整数单位取 0.1 个百分点。
-- 模拟评估列 PPO 46.8 高于 SFT 52k 39.2（差 76 = 7.6 个百分点），但人类评估列 PPO 55.1 对 ChatGPT* 52.9 只领先 22（2.2 个百分点）；
-- 同表中 SFT 52k 与 SFT 10k 的模拟胜率次序（39.2 > 36.7）与人类胜率次序（40.7 < 44.3）相反。
table_fact AlpacaFarm.ppoGapsAndSftRankingFlipBetweenSimulatedAndHuman :
    (468 : Int) - 392 = 76 ∧ (551 : Int) - 529 = 22 ∧
      ((392 : Int) - 367) * ((407 : Int) - 443) < 0


-- VisionBench.lean


-- 物理页 P463（正文 p.6）Table 2：视觉感知全部用 accuracy（%），此处只用 MCI 组的 COCO 行，不与 OC 组同名 COCO 行混用。
-- 整数单位 0.01 个百分点：InstructBLIP 87.81 与 BLIP2 86.06 差 175（1.75 个百分点）；同表 ImgCls 的 ImageNet1K 上 mPLUG-Owl 26.68 与 LLaVA 23.50 差 318（3.18 个百分点）。
paired_gaps VisionBench.instructBlipAndMplugOwlAccuracyGaps (8781, 8606, 175) (2668, 2350, 318)


-- RobertaMask.lean


-- 物理页 P165（正文 p.4）Table 1：BERT_BASE 重实现，5 个随机种子中位数；SQuAD 2.0 列为 F1，MNLI-m 与 SST-2 列为 accuracy（%）。
-- 整数单位 0.1 分：dynamic 减 static 在 SQuAD 2.0 为 +4（78.7 对 78.3）、MNLI-m 为 -3（84.0 对 84.3）、SST-2 为 +4（92.9 对 92.5），故并非各列普遍更优。
table_fact RobertaMask.dynamicMinusStaticMaskingPerColumn :
    (787 : Int) - 783 = 4 ∧ (840 : Int) - 843 = -3 ∧ (929 : Int) - 925 = 4


-- SearchModel.lean


-- 物理页 P028（正文 p.10）Table 3：MS MARCO 列为 MRR@10、TREC DL 19/20 列为 NDCG@10，均已按百分数报告，整数单位 0.1 分。
-- 同一 TREC DL 19 列：Listwise rank + LLaMA_7b 72.9 对 E5large-v2 70.9 差 20（2.0 分）；同一 MS MARCO 列：41.7 对 BM25 18.4 差 233（23.3 分）。
paired_gaps SearchModel.listwiseLlama7bGapsOnDl19AndMsMarco (729, 709, 20) (417, 184, 233)


-- BanditPrompts.lean


-- 物理页 P473（正文 p.6）Table 1：报告的是 3 个随机种子下最佳指令的平均测试准确率（括号内为标准误，此处只用均值）。
-- 以 0.0001 准确率为整数单位：antonyms 任务 INSTINCT 0.8467 对 InstructZero 0.8267 差 200（0.0200），对 APE 0.6367 差 2100（0.2100）。
paired_gaps BanditPrompts.instinctMeanAccuracyGapsOnAntonyms (8467, 8267, 200) (8467, 6367, 2100)


-- SummaryJudge.lean


-- 物理页 P027（正文 p.4）Table 1（SummEval）：Spearman ρ，无量纲，范围 [-1,1]，整数单位取 0.001。
-- 同一 relevance 维度、同一 sample 层次：ChatGPT 0.433 对 ROUGE-1 0.326 差 107；同一 coherence 维度、system 层次：ChatGPT 0.832 对 BARTScore_cnn_s_h 0.700 差 132。
paired_gaps SummaryJudge.chatGptSpearmanGapsOnSummEval (433, 326, 107) (832, 700, 132)


-- CodeGenTwo.lean


-- 物理页 P175（正文 p.7）Table 2：HumanEval 与 Infill-Single 均为 zero-shot 代码生成的 pass@1（%），两列同指标不混用。
-- 整数单位 0.01 个百分点：Decoder（causal）减 Prefix-LM 在 HumanEval 为 128（7.99 对 6.71），在 Infill-Single 为 426（43.37 对 39.11）。
paired_gaps CodeGenTwo.causalDecoderMinusPrefixLmPassAt1 (799, 671, 128) (4337, 3911, 426)


-- ContextPosition.lean


-- 物理页 P012（正文 p.5）Table 1：多文档问答的 closed-book 与 oracle 准确率（%），与 Figure 5 的答案位置实验无关。
-- 整数单位 0.1 个百分点：GPT-3.5-Turbo 由 56.1 升到 88.3，增量 322（32.2 个百分点）；LongChat-13B (16K) 由 35.0 升到 83.4，增量 484（48.4 个百分点）。
paired_gaps ContextPosition.oracleMinusClosedBookAccuracyGain (883, 561, 322) (834, 350, 484)


-- RankingConsistency.lean


-- 物理页 P402（正文 p.3）Table 2：同一 Overall 行、同一 Top-1 consistency rate 列（比率 0–1），one-by-one 0.6836、one-for-all 0.3483。
-- 以 0.0001 为整数单位差 3353（0.3353）；同一 Overall 行的 Spearman 列 0.5321 对 0.5006 差 315（0.0315），两列不混用。
paired_gaps RankingConsistency.oneByOneMinusOneForAllOnOverallRow (6836, 3483, 3353)
  (5321, 5006, 315)


-- LongContext.lean
-- p.4 Table 1（标准短上下文基准）Math 列：70B 的 Llama2 为 35.2、Llama2-Long 为 41.3（百分比，统一放大 10 倍记为 0.1 个百分点）。
-- 只核验短上下文 Math 列的两种上下文配置差 61（即 6.1 个百分点），不据此断言长上下文性能。


/- 短上下文 Math 列：Llama2-Long-70B 减 Llama2-70B 的得分差（单位 0.1 个百分点）。 -/
table_fact LongContext.llama2Long70bMathExceedsLlama2Math :
    413 - 352 = 61 ∧ 352 < 413


-- OlmoCorpus.lean
-- p.3 Table 2（Dolma 组成，token 数以 GPT-NeoX 分词器统计，单位十亿 token）：Common Crawl 网页 2180、Total 2668。
-- 保留原文的近似精度与十亿 token 单位，核验网页源严格超过总量一半（2×2180 > 2668），其余源合计 488。


/- Dolma 中 Common Crawl 网页 token 数（十亿）超过全库总量的一半。 -/
table_fact OlmoCorpus.commonCrawlTokensExceedHalfOfDolma :
    2 * 2180 > 2668 ∧ 2668 - 2180 = 488


-- ModelGrowth.lean
-- p.2 Table 1（FLM-101B 各增长阶段部分配置）：三阶段参数 16B、51B、101B，Tokens 列 245.37B、39.64B、26.54B（十亿 token）。
-- 以 0.01B token 为整数单位（24537/3964/2654）核验单次训练三阶段 token 合计 31155，即 311.55B，与正文“约 3000 亿 token”一致。


/- 16B→51B→101B 增长过程中三阶段续训 token 之和（单位 0.01B token）等于 31155。 -/
table_fact ModelGrowth.growthStagesTokenTotal :
    24537 + 3964 + 2654 = 31155


-- MathReason.lean
-- p.6 Table 1（Minerva 技术训练集构成）：Math Web Pages 47.5%、arXiv 47.5%、General Natural Language 5%。
-- 以 0.1 个百分点为整数单位（475/475/50）核验份额合计恰为 1000（100%），且两个数学来源份额相等、各为通用语料的 9.5 倍（95:10）。


/- 技术训练集三类来源份额（单位 0.1 个百分点）合计 100%，两数学源等量且均高于通用语料。 -/
table_fact MathReason.technicalMixSharesSumToFullPercent :
    475 + 475 + 50 = 1000 ∧ 475 = 475 ∧ 50 < 475


-- LongTextData.lean
-- p.7 Table 3（LongBench，同一评测条件）Total 列：InternLM2-7B 基线 45.43，加 LongWanjuan 后 50.26；LLaMA2-7B 加 LongWanjuan 为 33.10。
-- 分数放大 100 倍记为 0.01 分；核验提议配方对 InternLM2-7B 的 Total 增益为 483（4.83 分），且高于 LongChat-v1.5-7B-32K 的 33.22。


/- LongBench Total 列：提议数据配方的绝对增益（0.01 分）与相对基线的严格提升。 -/
table_fact LongTextData.longWanjuanImprovesInternLM2Total :
    5026 - 4543 = 483 ∧ 4543 < 5026 ∧ 3322 < 5026


-- AdapterFamily.lean
-- p.6 Table 3（六个数学推理数据集平均准确率 Avg 列，Series/Parallel 瓶颈 256、LoRA rank 32、Prefix 10 虚拟 token 的配置）。
-- LLaMA13B：LoRA 65.4、Parallel 64.4（放大 10 倍为 0.1 个百分点）；仅核验该配置该列差 10（1.0 个百分点），不外推其他基座或秩设置。


/- LLaMA13B 在 Table 3 指定配置下 Avg 列 LoRA 减 Parallel 的差（单位 0.1 个百分点）。 -/
table_fact AdapterFamily.llama13bLoRAExceedsParallelOnAverage :
    654 - 644 = 10 ∧ 644 < 654


-- PerceptionLanguage.lean
-- p.9 Table 2（zero-shot image captioning，COCO Karpathy test 与 Flickr30k test）CIDEr 列：KOSMOS-1 (1.6B) 为 84.7 / 67.1，MetaLM 为 82.2 / 43.4。
-- 放大 10 倍记为 0.1 CIDEr；核验同数据集同指标下 KOSMOS-1 减 MetaLM 在 COCO 为 25（2.5）、Flickr30k 为 237（23.7），排除带示例的 Flamingo 行。


/- 真 zero-shot CIDEr 差（单位 0.1 CIDEr）：COCO 与 Flickr30k 上 KOSMOS-1 均高于 MetaLM。 -/
table_fact PerceptionLanguage.kosmos1ExceedsMetaLMOnZeroShotCider :
    847 - 822 = 25 ∧ 671 - 434 = 237


