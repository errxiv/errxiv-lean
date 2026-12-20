CREATE TABLE papers(w TEXT PRIMARY KEY, title TEXT, authors TEXT, year TEXT, doi TEXT, sha256 TEXT, in_atlas INTEGER, arxiv TEXT, raw_json TEXT);

CREATE TABLE locations(ref TEXT PRIMARY KEY,w TEXT REFERENCES papers, label TEXT, status TEXT, initial_cluster TEXT, excerpt TEXT);

CREATE TABLE modules(path TEXT PRIMARY KEY, sha256 TEXT, rebuild_match INTEGER, source TEXT);

CREATE TABLE declarations(name TEXT PRIMARY KEY, path TEXT REFERENCES modules,line INTEGER,axioms TEXT);

CREATE TABLE cards(kind TEXT,id TEXT,title TEXT,body TEXT,raw_json TEXT,PRIMARY KEY(kind,id));

CREATE TABLE sources(kind TEXT,id TEXT,seq INTEGER,w TEXT REFERENCES papers, ref TEXT,label TEXT,scope TEXT,PRIMARY KEY(kind,id,seq),FOREIGN KEY(kind,id) REFERENCES cards);

CREATE TABLE card_proofs(kind TEXT,id TEXT,seq INTEGER,name TEXT REFERENCES declarations,PRIMARY KEY(kind,id,seq),FOREIGN KEY(kind,id) REFERENCES cards);

CREATE TABLE source_proofs(kind TEXT,id TEXT,seq INTEGER,ord INTEGER,name TEXT REFERENCES declarations,PRIMARY KEY(kind,id,seq,ord),FOREIGN KEY(kind,id,seq) REFERENCES sources);

CREATE TABLE group_rules(group_id TEXT,seq INTEGER,rule TEXT,name TEXT REFERENCES declarations,PRIMARY KEY(group_id,seq));

CREATE TABLE reviews(stage TEXT,ref TEXT,w TEXT REFERENCES papers,old_page INTEGER,page INTEGER,verdict TEXT,reason TEXT,boundary TEXT,raw_json TEXT,PRIMARY KEY(stage,ref));

CREATE TABLE reading(plan TEXT,w TEXT REFERENCES papers,selected INTEGER,mandatory INTEGER,possible INTEGER,scope TEXT,PRIMARY KEY(plan,w));

CREATE TABLE swaps(w TEXT PRIMARY KEY REFERENCES papers,selected INTEGER,missing INTEGER,replace_with TEXT,raw_json TEXT);

CREATE TABLE synthetic_samples(batch TEXT,id TEXT,example TEXT,source TEXT,draft TEXT,expected TEXT,raw_json TEXT,PRIMARY KEY(batch,id));

CREATE TABLE votes(batch TEXT,id TEXT,model TEXT,vote TEXT,PRIMARY KEY(batch,id,model),FOREIGN KEY(batch,id) REFERENCES synthetic_samples);

CREATE VIEW evidence AS SELECT s.kind,s.id,s.seq,s.ref,s.w,s.label,s.scope,p.title,p.sha256,r.stage,r.old_page,r.page,r.verdict,r.boundary FROM sources s JOIN papers p USING(w) LEFT JOIN reviews r ON r.ref=s.ref AND r.w=s.w;

CREATE VIEW proof_index AS SELECT cp.kind,cp.id,cp.name,d.path,d.line,m.sha256,m.rebuild_match,d.axioms FROM card_proofs cp JOIN declarations d ON d.name=cp.name JOIN modules m ON m.path=d.path;

CREATE TABLE recheck_build(module TEXT PRIMARY KEY,source_path TEXT,sha256 TEXT,dependencies TEXT);

CREATE TABLE review_proofs(stage TEXT,ref TEXT,name TEXT,file TEXT,line INTEGER,signature TEXT,axioms TEXT,PRIMARY KEY(stage,ref,name),FOREIGN KEY(stage,ref) REFERENCES reviews);

CREATE TABLE relations("模型" TEXT,"前件（同时成立）" TEXT,"方向" TEXT,"后件" TEXT,"证明" TEXT);

CREATE TABLE derivations("模型" TEXT,"分组" TEXT,"标识" TEXT,"命题" TEXT,"由示例起点出发的步数" TEXT,"上一步（同时成立）" TEXT,"Lean" TEXT,"适用条件" TEXT);

CREATE TABLE paper_pairs("论文A" TEXT,"论文B" TEXT,"共同子命题" TEXT,"A引用B" TEXT,"B引用A" TEXT);

CREATE TABLE candidates("组" TEXT,"A" TEXT,"B" TEXT,"原文A" TEXT,"原文B" TEXT,"批次" TEXT,"依据A" TEXT,"依据B" TEXT,"A补充" TEXT,"B补充" TEXT,"比较记录" TEXT,"相关证明，核对范围以原表为准" TEXT);

CREATE TABLE withdrawn("编号" TEXT,"原页" TEXT,"原登记" TEXT,"撤下理由" TEXT);

CREATE TABLE truth_table("输入位" TEXT,"已知" TEXT,"目标" TEXT,"中文" TEXT,"结论" TEXT,"可用反例" TEXT);

CREATE TABLE minimal("起点" TEXT,"目标" TEXT,"已知条件" TEXT,"可保证" TEXT,"各删去一项后可用的反例" TEXT);

CREATE TABLE citations("引用方" TEXT,"被引用方" TEXT);

CREATE TABLE chains("读物编号或补充" TEXT,"模型" TEXT,"主题" TEXT,"组内表述数" TEXT,"各项名称" TEXT,"适用条件" TEXT);

CREATE TABLE alignment("位置" TEXT,"OpenAlex" TEXT,"页" TEXT,"分项" TEXT,"定义与域" TEXT,"原页到数学" TEXT,"Lean 读回与边界" TEXT,"对应证明或诊断" TEXT,"文件位置" TEXT,"故意改译" TEXT,"复核结论" TEXT,"题名" TEXT,"作者" TEXT,"年" TEXT,"DOI" TEXT,"原版 SHA256" TEXT);

CREATE INDEX source_ref ON sources(ref,w);

CREATE INDEX location_paper ON locations(w);

CREATE INDEX proof_name ON card_proofs(name);

CREATE INDEX review_paper ON reviews(w);
