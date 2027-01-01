module

public import SymPlGH.Paper.Section14PlusDiscKeyFold
public import SymPlGH.Paper.Section14PlusDiscKeyToks

/-!
# The templates of the keys of the parts of a node (Lemma 14.36)

The keys of the parts of a node (`nodeDiscKeys`) are fixed tokens and the keys of parts of the nodes it reads. As three
templates (`keyTms`: the disc, the construction, the port), the part `c` of the node `a` referred to as the entry
`3a + c`, they are read off the node, fixed tokens `lit` (the keys of a fixed tensor, of a detached tree, of the fixed
local tensors of the map of a rotated form), whether the data of the map of a rotated form is present (`rok`) and the
choice of a composite of two nodes (`cond`), where these meet `KeyLitSpec`. Then every template gives the tokens of its
part from the tokens of the parts of the nodes it reads (`assemble_keyTms`). The keys of the parts of the nodes are a
fold whose every step reads the earlier nodes only (`discKeyParts_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Paper.Section14Composite

/-- The part `c` of the keys of a node: the disc, the construction, the port. -/
def KeyParts.part (kp : KeyParts) : ℕ → List PlusVarKey
  | 0 => kp.disc
  | 1 => kp.body
  | _ => kp.port

/-- A reference to the part `c` of the node `a`. -/
abbrev kref (a c : ℕ) : Seg := .inr (3 * a + c)

/-- **The templates of the three parts of the keys of a node.** -/
def keyTms (lit : List CToken) (rok cond : Bool) : ENode → List (Option (List Seg))
  | .fixed _ _ _ => [some [.inl lit], some [.inl lit], some [.inl lit]]
  | .fixedMap _ _ _ => [some [.inl lit], some [.inl lit], some [.inl lit]]
  | .cup _ => [some [], some [], some []]
  | .ident _ => [some [], some [], some []]
  | .transport _ _ _ => [some [], some [], some []]
  | .juxt a b => [some [kref a 0, kref b 0], some [kref a 1, kref b 1], some []]
  | .mtensor a b => [some [kref a 0, kref b 0], some [kref a 1, kref b 1], some [kref a 2, kref b 2]]
  | .placeCup _ a _ => [some [kref a 0], some [kref a 0], some [kref a 2]]
  | .rotate a _ => [some [kref a 0], some [kref a 0], some []]
  | .close a _ _ => [some [kref a 0], some [kref a 0], some []]
  | .bend a _ => [some [kref a 0], some [kref a 0], some []]
  | .apply m a => [some [kref a 2, kref m 1], some [kref a 2, kref m 1], some []]
  | .mcomp a b =>
      if cond then [some [kref a 0], some [kref a 0], some []]
      else [some [kref a 2, kref b 1], some [kref a 2, kref b 1], some []]
  | .scalar _ a => [some [kref a 0], some [kref a 1], some [kref a 2]]
  | .detached _ _ => [some [.inl lit], some [.inl lit], some []]
  | .rotMap _ _ j _ =>
      [some (.inl lit :: if rok then [kref j 0] else []), some (.inl lit :: if rok then [kref j 0] else []), some []]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (penv : ℕ → NodeParts P)

/-- **The fixed tokens, the presence of the data of a map of a rotated form and the choice of a composite meet the keys
of the node `k`**, whose earlier nodes have the keys `env`. -/
def KeyLitSpec (env : ℕ → KeyParts) (k : ℕ) (lit : List CToken) (rok cond : Bool) : ENode → Prop
  | .fixed _ s g => lit = (occKeys leg k 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))).map keyTok
  | .fixedMap _ s g => lit = (occKeys leg k 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))).map keyTok
  | .detached t w => lit = (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).disc.map keyTok
  | .rotMap tR tL j kk => ∀ dk, (rotD k tR tL j kk dk).map keyTok = lit ++ if rok then dk.map keyTok else []
  | .mcomp a b => nodeDiscKeys Cat ws leg K legs rotD penv env k (.mcomp a b) =
      if cond then KeyParts.ofDisc (env a).disc else KeyParts.comp (env a) (env b)
  | _ => True

theorem assemble_some_of (acc : List (Option (List CToken))) (f : Seg → List CToken) :
    ∀ segs : List Seg, (∀ g ∈ segs, resolveSeg acc g = some (f g)) →
      assemble (some segs) (fun j => acc.getD j none) = some (segs.flatMap f) := by
  intro segs h
  rw [assemble_eq, Option.bind_some, if_pos]
  · congr 1
    simp only [List.flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g hg
    simp [h g hg]
  · simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro g hg
    simp [h g hg]

/-- The tokens of the parts of the nodes a node reads are in the fold so far. -/
def KeyEnvOK (env : ℕ → KeyParts) (acc : List (Option (List CToken))) (e : ENode) : Prop :=
  ∀ a ∈ e.refs, ∀ c < 3, acc.getD (3 * a + c) none = some (((env a).part c).map keyTok)

/-- The tokens a segment stands for: fixed tokens, or the tokens of the part `q % 3` of the node `q / 3`. -/
def keySegVal (env : ℕ → KeyParts) : Seg → List CToken
  | .inl t => t
  | .inr q => ((env (q / 3)).part (q % 3)).map keyTok

@[simp] theorem keySegVal_kref (env : ℕ → KeyParts) (a c : ℕ) (hc : c < 3) :
    keySegVal env (kref a c) = ((env a).part c).map keyTok := by
  have h1 : (3 * a + c) / 3 = a := by omega
  have h2 : (3 * a + c) % 3 = c := by omega
  simp [keySegVal, kref, h1, h2]

theorem resolve_kref {env : ℕ → KeyParts} {acc : List (Option (List CToken))} {e : ENode} (henv : KeyEnvOK env acc e)
    {a c : ℕ} (ha : a ∈ e.refs) (hc : c < 3) : resolveSeg acc (kref a c) = some (keySegVal env (kref a c)) := by
  rw [keySegVal_kref env a c hc]
  exact henv a ha c hc

theorem detached_keys_body (env : ℕ → KeyParts) (k : ℕ) (t : RTree) (w : ℕ) :
    (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).body =
        (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).disc ∧
      (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).port = [] := by
  simp only [nodeDiscKeys]
  split <;> exact ⟨rfl, rfl⟩

theorem detached_keys_body' (env : ℕ → KeyParts) (k : ℕ) (t : RTree) (w : ℕ) :
    (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).body =
      (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).disc :=
  (detached_keys_body Cat ws leg K legs rotD penv env k t w).1

theorem detached_keys_port (env : ℕ → KeyParts) (k : ℕ) (t : RTree) (w : ℕ) :
    (nodeDiscKeys Cat ws leg K legs rotD penv env k (.detached t w)).port = [] :=
  (detached_keys_body Cat ws leg K legs rotD penv env k t w).2

section Asm

variable {acc : List (Option (List CToken))}

theorem asm0 : assemble (some []) (fun j => acc.getD j none) = some [] := rfl

theorem asmL (t : List CToken) : assemble (some [.inl t]) (fun j => acc.getD j none) = some t := by
  simp [assemble]

theorem asm1 {p : ℕ} {x : List CToken} (h : acc.getD p none = some x) :
    assemble (some [.inr p]) (fun j => acc.getD j none) = some x := by
  rw [List.getD_eq_getElem?_getD] at h
  simp [assemble, h]

theorem asm2 {p q : ℕ} {x y : List CToken} (h1 : acc.getD p none = some x) (h2 : acc.getD q none = some y) :
    assemble (some [.inr p, .inr q]) (fun j => acc.getD j none) = some (x ++ y) := by
  rw [List.getD_eq_getElem?_getD] at h1 h2
  simp [assemble, h1, h2]

theorem asmLR (t : List CToken) {p : ℕ} {x : List CToken} (h : acc.getD p none = some x) :
    assemble (some [.inl t, .inr p]) (fun j => acc.getD j none) = some (t ++ x) := by
  rw [List.getD_eq_getElem?_getD] at h
  simp [assemble, h]

end Asm

/-- **Every template of a node gives the tokens of its part**, from the tokens of the parts of the nodes it reads. -/
theorem assemble_keyTms (env : ℕ → KeyParts) (k : ℕ) (e : ENode) (lit : List CToken) (rok cond : Bool)
    (acc : List (Option (List CToken))) (henv : KeyEnvOK env acc e)
    (hlit : KeyLitSpec Cat ws leg K legs rotD penv env k lit rok cond e) :
    ∀ c < 3, assemble ((keyTms lit rok cond e).getD c none) (fun j => acc.getD j none) =
      some (((nodeDiscKeys Cat ws leg K legs rotD penv env k e).part c).map keyTok) := by
  intro c hc
  have h3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  cases e with
  | fixed t s g =>
      simp only [KeyLitSpec] at hlit
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, List.getD_cons_zero, List.getD_cons_succ] <;>
        rw [asmL] <;> simp [nodeDiscKeys, KeyParts.part, hlit]
  | fixedMap t s g =>
      simp only [KeyLitSpec] at hlit
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, List.getD_cons_zero, List.getD_cons_succ] <;>
        rw [asmL] <;> simp [nodeDiscKeys, KeyParts.part, hlit]
  | cup _ => rcases h3 with rfl | rfl | rfl <;>
      simp only [keyTms, List.getD_cons_zero, List.getD_cons_succ] <;> rw [asm0] <;> simp [nodeDiscKeys, KeyParts.part]
  | ident _ => rcases h3 with rfl | rfl | rfl <;>
      simp only [keyTms, List.getD_cons_zero, List.getD_cons_succ] <;> rw [asm0] <;> simp [nodeDiscKeys, KeyParts.part]
  | transport _ _ _ => rcases h3 with rfl | rfl | rfl <;>
      simp only [keyTms, List.getD_cons_zero, List.getD_cons_succ] <;> rw [asm0] <;> simp [nodeDiscKeys, KeyParts.part]
  | juxt a b =>
      have ha := henv a (by simp [ENode.refs])
      have hb := henv b (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm2 (ha 0 (by omega)) (hb 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm2 (ha 1 (by omega)) (hb 1 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm0]; simp [nodeDiscKeys, KeyParts.part]
  | mtensor a b =>
      have ha := henv a (by simp [ENode.refs])
      have hb := henv b (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm2 (ha 0 (by omega)) (hb 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm2 (ha 1 (by omega)) (hb 1 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm2 (ha 2 (by omega)) (hb 2 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
  | placeCup _ a _ =>
      have ha := henv a (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm1 (ha 2 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
  | rotate a _ =>
      have ha := henv a (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
      · rw [asm0]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
  | close a _ _ =>
      have ha := henv a (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
      · rw [asm0]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
  | bend a _ =>
      have ha := henv a (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
      · rw [asm0]; simp [nodeDiscKeys, KeyParts.part, KeyParts.ofDisc]
  | scalar _ a =>
      have ha := henv a (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm1 (ha 0 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm1 (ha 1 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
      · rw [asm1 (ha 2 (by omega))]; simp [nodeDiscKeys, KeyParts.part]
  | apply m a =>
      have ha := henv a (by simp [ENode.refs])
      have hm := henv m (by simp [ENode.refs])
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, kref, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm2 (ha 2 (by omega)) (hm 1 (by omega))]
        simp [nodeDiscKeys, KeyParts.part, KeyParts.comp, KeyParts.ofDisc]
      · rw [asm2 (ha 2 (by omega)) (hm 1 (by omega))]
        simp [nodeDiscKeys, KeyParts.part, KeyParts.comp, KeyParts.ofDisc]
      · rw [asm0]; simp [nodeDiscKeys, KeyParts.part, KeyParts.comp, KeyParts.ofDisc]
  | mcomp a b =>
      simp only [KeyLitSpec] at hlit
      have ha := henv a (by simp [ENode.refs])
      have hb := henv b (by simp [ENode.refs])
      rw [hlit]
      rcases cond <;> rcases h3 with rfl | rfl | rfl <;>
        simp only [keyTms, kref, Bool.false_eq_true, ite_true, ite_false, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asm2 (ha 2 (by omega)) (hb 1 (by omega))]; simp [KeyParts.part, KeyParts.comp, KeyParts.ofDisc]
      · rw [asm2 (ha 2 (by omega)) (hb 1 (by omega))]; simp [KeyParts.part, KeyParts.comp, KeyParts.ofDisc]
      · rw [asm0]; simp [KeyParts.part, KeyParts.comp, KeyParts.ofDisc]
      · rw [asm1 (ha 0 (by omega))]; simp [KeyParts.part, KeyParts.ofDisc]
      · rw [asm1 (ha 0 (by omega))]; simp [KeyParts.part, KeyParts.ofDisc]
      · rw [asm0]; simp [KeyParts.part, KeyParts.ofDisc]
  | detached t w =>
      simp only [KeyLitSpec] at hlit
      rcases h3 with rfl | rfl | rfl <;> simp only [keyTms, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asmL]; simp [KeyParts.part, hlit]
      · rw [asmL]; simp [KeyParts.part, hlit, detached_keys_body']
      · rw [asm0]; simp [KeyParts.part, detached_keys_port]
  | rotMap tR tL j kk =>
      simp only [KeyLitSpec] at hlit
      have hj := henv j (by simp [ENode.refs])
      have hd : (nodeDiscKeys Cat ws leg K legs rotD penv env k (.rotMap tR tL j kk)) =
          KeyParts.ofDisc (rotD k tR tL j kk (env j).disc) := rfl
      rw [hd]
      rcases rok <;> rcases h3 with rfl | rfl | rfl <;>
        simp only [keyTms, kref, Bool.false_eq_true, ite_true, ite_false, List.getD_cons_zero, List.getD_cons_succ]
      · rw [asmL]; simp [KeyParts.part, KeyParts.ofDisc, hlit]
      · rw [asmL]; simp [KeyParts.part, KeyParts.ofDisc, hlit]
      · rw [asm0]; simp [KeyParts.part, KeyParts.ofDisc]
      · rw [asmLR _ (hj 0 (by omega))]; simp [KeyParts.part, KeyParts.ofDisc, hlit]
      · rw [asmLR _ (hj 0 (by omega))]; simp [KeyParts.part, KeyParts.ofDisc, hlit]
      · rw [asm0]; simp [KeyParts.part, KeyParts.ofDisc]

/-! ## The keys of all nodes as a fold -/

/-- The keys of the parts of a node read the keys of the nodes it refers to only. -/
theorem nodeDiscKeys_congr (env env' : ℕ → KeyParts) (k : ℕ) (e : ENode) (h : ∀ a ∈ e.refs, env a = env' a) :
    nodeDiscKeys Cat ws leg K legs rotD penv env k e = nodeDiscKeys Cat ws leg K legs rotD penv env' k e := by
  cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;>
    simp only [nodeDiscKeys, h]
  all_goals first | rfl | (obtain ⟨h1, h2⟩ := h; simp only [h1, h2]) | (obtain ⟨h1, h2, h3⟩ := h; simp only [h3])

theorem length_discKeysFrom : ∀ (i : ℕ) (acc : List KeyParts) (es : List ENode),
    (discKeysFrom Cat ws leg K legs rotD penv i acc es).length = acc.length + es.length
  | _, _, [] => by simp [discKeysFrom]
  | i, acc, e :: es => by
      rw [discKeysFrom, length_discKeysFrom (i + 1) _ es]; simp; omega

theorem discKeysFrom_getD_prefix : ∀ (i : ℕ) (acc : List KeyParts) (es : List ENode) (j : ℕ), j < acc.length →
    (discKeysFrom Cat ws leg K legs rotD penv i acc es).getD j ⟨[], [], []⟩ = acc.getD j ⟨[], [], []⟩
  | _, _, [], _, _ => rfl
  | i, acc, e :: es, j, hj => by
      rw [discKeysFrom, discKeysFrom_getD_prefix (i + 1) _ es j (by simp; omega), List.getD_append _ _ _ _ hj]

theorem discKeysFrom_getD_at : ∀ (acc : List KeyParts) (es : List ENode) (k : ℕ) (hk : k < es.length),
    (discKeysFrom Cat ws leg K legs rotD penv acc.length acc es).getD (acc.length + k) ⟨[], [], []⟩ =
      nodeDiscKeys Cat ws leg K legs rotD penv
        (fun j => if j < acc.length + k then
          (discKeysFrom Cat ws leg K legs rotD penv acc.length acc es).getD j ⟨[], [], []⟩ else ⟨[], [], []⟩)
        (acc.length + k) es[k]
  | _, [], _, hk => by simp at hk
  | acc, e :: es, 0, _ => by
      have hx := discKeysFrom_getD_prefix Cat ws leg K legs rotD penv (acc.length + 1)
        (acc ++ [nodeDiscKeys Cat ws leg K legs rotD penv (fun j => acc.getD j ⟨[], [], []⟩) acc.length e]) es
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [discKeysFrom, hx acc.length (by simp), List.getD_append_right _ _ _ _ le_rfl]
      simp only [Nat.sub_self, List.getD_cons_zero]
      congr 1
      funext j
      split_ifs with hj
      · rw [hx j (by simp; omega), List.getD_append _ _ _ _ hj]
      · rw [List.getD_eq_default _ _ (by omega)]
  | acc, e :: es, k + 1, hk => by
      have ih := discKeysFrom_getD_at
        (acc ++ [nodeDiscKeys Cat ws leg K legs rotD penv (fun j => acc.getD j ⟨[], [], []⟩) acc.length e]) es k
        (by simpa using hk)
      simp only [List.length_append, List.length_singleton] at ih
      rw [discKeysFrom]
      rw [show acc.length + (k + 1) = acc.length + 1 + k by omega]
      exact ih

/-- **The keys of the parts of a node of the fold**: read off the keys of the earlier nodes it refers to. -/
theorem discKeyParts_getD (es : List ENode) (k : ℕ) (hk : k < es.length) (hb : ∀ a ∈ es[k].refs, a < k) :
    (discKeysFrom Cat ws leg K legs rotD penv 0 [] es).getD k ⟨[], [], []⟩ =
      nodeDiscKeys Cat ws leg K legs rotD penv
        (fun j => (discKeysFrom Cat ws leg K legs rotD penv 0 [] es).getD j ⟨[], [], []⟩) k es[k] := by
  have h := discKeysFrom_getD_at Cat ws leg K legs rotD penv [] es k hk
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  apply nodeDiscKeys_congr
  intro a ha
  rw [if_pos (hb a ha)]

end SymPlGH.Paper.Section14Record
