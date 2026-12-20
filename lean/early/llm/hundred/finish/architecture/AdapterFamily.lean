-- p.6 Table 3（六个数学推理数据集平均准确率 Avg 列，Series/Parallel 瓶颈 256、LoRA rank 32、Prefix 10 虚拟 token 的配置）。
-- LLaMA13B：LoRA 65.4、Parallel 64.4（放大 10 倍为 0.1 个百分点）；仅核验该配置该列差 10（1.0 个百分点），不外推其他基座或秩设置。
namespace AdapterFamily

/-- LLaMA13B 在 Table 3 指定配置下 Avg 列 LoRA 减 Parallel 的差（单位 0.1 个百分点）。 -/
theorem llama13bLoRAExceedsParallelOnAverage :
    654 - 644 = 10 ∧ 644 < 654 := by
  decide

end AdapterFamily
