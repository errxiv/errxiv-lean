import LegacyColumns
import ReportedMeasurements

legacy_grid SentimentUnit [nbSvm, sentimentUnit, fullRepresentation] [Error]

legacy_grid ErnieCorpus [web, search] [CorpusInHundredMillionTokens]

legacy_table ChatTraining [
  opt13bTrainingInTenthHours,
  opt30bTrainingInTenthHours,
  opt13bCostInUSD,
  opt30bCostInUSD
]

legacy_grid ToolCorpus [singleFunctionCall, multipleFunctionCall, total] [Instances]

legacy_table RecInstructions [
  fineGrainedPreferenceInstructions,
  fineGrainedIntentionInstructions,
  fineGrainedTotalInstructions,
  coarsePreferenceTemplates,
  coarseIntentionTemplates,
  coarseCombinedTemplates,
  coarseTotalTemplates
]

legacy_grid DataStock [indexed, whole] [WebMedianInTrillionTokens, WebLowerInTrillionTokens,
  WebUpperInTrillionTokens]

legacy_grid NewsSummaries [cnn, bbc] [BestBrio, BestT0, BestGpt3D2]

legacy_grid TranslationPrompt [templateAwo, templateBwo, templateCwo, templateDwo, templateEwo,
  templateFwo] [Break]

legacy_grid HierCode [flat, hierarchical] [Pass]

legacy_table Autoformalize [
  inspectedProblems,
  perfectlyTranslated,
  failedTranslations
]

legacy_table UncertainTree [
  totBreadthOne,
  toutBreadthOne,
  totBreadthFive,
  toutBreadthFive,
  cotSelfConsistency
]

legacy_grid RecommendationRank [sequential, recencyFocused, inContext] [NdcgMl1m]

legacy_grid HallucinationEval [chatgpt, alpaca7b] [OpenDomainHallucinationRate,
  SummarizationRecognitionAccuracy]

legacy_grid GlmQuant [mmlu, lambada] [Fp16InHundredthPoint, Int4InHundredthPoint]

legacy_table ChunkMemory [
  chunkSize10bYard,
  chunkSize18bYard,
  util10bYardInHundredthPercent,
  util18bYardInHundredthPercent
]

legacy_grid ReasoningSuite [mnli, anli, qnli, medNli, radQnli] [SizeK]

legacy_grid ProcedurePrompts [wikiplan, recipeplan] [PlanAccuracyWin]

legacy_grid RecurrentWriter [coherentVsRe3, coherentVsDoc] [Ours, Baseline]

legacy_grid ExpertAssistant [function, functionUsage, runningExample, explanation]
  [AccuracyPermille]

legacy_grid Interrogate [gpt3, llama2SevenB, llama2ThirteenB] [HallucinationRates]

legacy_grid SyntheticRerank [bm25, miniLmHuman, miniLmChatGpt] [NdcgAtTen]
