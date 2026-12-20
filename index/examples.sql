-- SQLite 只读示例。逐条执行即可。编号用文本，保留前导零。
-- 1 同一位置支撑一个方向，也能反驳另一个方向
SELECT s.kind,s.id,s.ref,s.scope,p.title,p.doi,p.sha256
FROM sources s JOIN papers p USING(w) WHERE s.ref='T4584';

-- 2 两次复核的问题不同。此处能找到 Readback.lean 第 67 行
SELECT r.stage,r.verdict,r.boundary,t.name,t.file,t.line,t.signature,t.axioms
FROM reviews r JOIN review_proofs t USING(stage,ref)
WHERE r.ref='T4584' ORDER BY r.stage,t.line;

-- 3 旧定位与新物理页并存
SELECT ref,w,old_page,page,verdict,reason FROM reviews WHERE old_page<>page;

-- 4 复核记录没有与当前卡片直接关联的出处，保留到待匹配区
SELECT stage,ref,w,verdict FROM reviews r WHERE NOT EXISTS
(SELECT 1 FROM sources s WHERE s.w=r.w AND s.ref=r.ref);

-- 5 各卡片共用同一份 Lean 声明。去重时应保留全部引用
SELECT name,count(DISTINCT kind||'/'||id) AS n FROM card_proofs
GROUP BY name HAVING n>1 ORDER BY n DESC,name LIMIT 20;

-- 6 卡片的原文、选取范围、对应证明名。按单条来源连接，避免笛卡尔积
SELECT s.id,s.w,s.ref,s.scope,d.name,d.path,d.line,m.rebuild_match,d.axioms
FROM sources s JOIN source_proofs x USING(kind,id,seq)
JOIN declarations d ON x.name=d.name JOIN modules m ON m.path=d.path
WHERE s.kind='claims' AND s.id='C53';

-- 7 有多项前提时要同时成立。不能把 A + B → C 拆成 A → C 和 B → C
SELECT * FROM relations WHERE "前件（同时成立）" LIKE '%+%' LIMIT 15;

-- 8 等价组的序号与共同命题 C 编号各自独立
SELECT c.title,c.body,r.rule,r.name FROM cards c JOIN group_rules r ON c.id=r.group_id
WHERE c.kind='groups' AND c.id='01' ORDER BY r.seq;

-- 9 旧条目撤回后继续保留历史
SELECT * FROM withdrawn;

-- 10 合成题 V19 一组有多个不同译稿。以 batch 和 id 匹配每个模型的判断
SELECT s.batch,s.id,s.source,s.draft,s.expected,v.model,v.vote
FROM synthetic_samples s JOIN votes v USING(batch,id)
WHERE s.example='V19' AND v.vote<>s.expected;

-- 11 三种书单下，某一份最优方案与所有最优方案的交集
SELECT plan,sum(selected) AS size,sum(mandatory) AS always_selected
FROM reading GROUP BY plan ORDER BY size;

-- 12 删一篇后的具体代价。替代方案允许为空
SELECT w,title,missing,replace_with FROM swaps JOIN papers USING(w)
WHERE selected=1 ORDER BY missing DESC,w LIMIT 10;

-- 13 范围内每个命题有哪些极小前提，删除一项会遇到什么反例
SELECT * FROM minimal WHERE "目标"='V';

-- 14 论文之间共享命题和直接引用分开保留
SELECT * FROM paper_pairs LIMIT 10;

-- 15 证据视图按位置连接，可能重复。汇总请先回到正确层级
SELECT stage,verdict,count(*) AS cases,count(DISTINCT w) AS articles
FROM reviews GROUP BY stage,verdict ORDER BY stage,cases DESC;

