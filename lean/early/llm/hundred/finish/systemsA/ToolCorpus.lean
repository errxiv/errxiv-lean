namespace ToolCorpus

-- ToolAlpaca 论文印刷页 5 的表 1：总实例 3938 条，其中单函数调用 2512 条、多函数调用 1426 条，单位统一为“条实例”。
-- 两类之和等于总数 3938，两类之差为 1086 条（由报告数直接相减得到）。

def singleFunctionCallInstances : Nat := 2512

def multipleFunctionCallInstances : Nat := 1426

def totalInstances : Nat := 3938

theorem callKindInstanceCounts :
    singleFunctionCallInstances + multipleFunctionCallInstances = totalInstances ∧
      singleFunctionCallInstances - multipleFunctionCallInstances = 1086 := by
  decide

end ToolCorpus
