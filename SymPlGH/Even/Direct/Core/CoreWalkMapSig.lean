module

public import SymPlGH.Even.Direct.OracleFitsMapSig
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFamily
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens
public import SymPlGH.Evaluation.Odd.Record.TokenWalk
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly

/-!
# The walk of an island core with its coupons mapped

Lemmas 14.22 and 14.36, read along a map of coupon signatures
keeping the words of the coupons (as the embedding of a datum into the datum with mirrors).

The tests and the shape functions of a compressed expression (the leaf, local and strip tests, the kind of a node, the
numbers of variables, word nodes, tokens and visits, the input and output lengths, the top label and the output
selected word) are those of its map (`isLeafC_mapSig`, `coreKind_mapSig`, `topCL_mapSig`, `outOL_mapSig`, …), and the
probe evaluator at the lifts reads a mapped expression as the expression (`evalPL_mapSig`). Along an injective map, the
walk of a core and its probe evaluator are carried to the mapped expressions (`CoreWalk.mapSig`, `CoreEval.mapSig`,
reading their functions at the mapped expressions, `pushSig`): the arms of a visit commute with the map, the visits
reached from a mapped root are the maps of the visits reached (`CoreReached.mapSig`, `CoreReached.of_mapSig`,
`CoreReachedAt.mapSig`), and their entries, supports and direction labels agree. So the facts of the pair test at the
enlarged ports (`CoreNative.of_mapSig`) and the word tables at the nodes of a core (`CoreSegWordTables.of_mapSig`) pass
from the walk with the coupons mapped to the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct
open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- An expression whose mapped form is a composite is a composite of expressions mapping to its
factors. -/
theorem CExpr.mapSig_eq_comp {c : CExpr S} {A B : CExpr S'} (h : CExpr.mapSig f c = .comp A B) :
    ∃ a b, c = .comp a b ∧ CExpr.mapSig f a = A ∧ CExpr.mapSig f b = B := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.comp.injEq] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

/-- An expression whose mapped form is a tensor is a tensor of expressions mapping to its factors. -/
theorem CExpr.mapSig_eq_tensor {c : CExpr S} {A B : CExpr S'} (h : CExpr.mapSig f c = .tensor A B) :
    ∃ a b, c = .tensor a b ∧ CExpr.mapSig f a = A ∧ CExpr.mapSig f b = B := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.tensor.injEq] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

/-- An expression whose mapped form is an identity is that identity. -/
theorem CExpr.mapSig_eq_identity {c : CExpr S} {w : ℕ × Bool} (h : CExpr.mapSig f c = .identity w) :
    c = .identity w := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.identity.injEq] at h
  rw [h]

/-- An expression whose mapped form is a cap is that cap. -/
theorem CExpr.mapSig_eq_cap {c : CExpr S} {w : ℕ × Bool} (h : CExpr.mapSig f c = .cap w) : c = .cap w := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.cap.injEq] at h
  rw [h]

/-- An expression whose mapped form is a table is that table. -/
theorem CExpr.mapSig_eq_table {c : CExpr S} {l : ℕ} {s t : ℕ × Bool} (h : CExpr.mapSig f c = .table l s t) :
    c = .table l s t := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.table.injEq] at h
  rw [h.1, h.2.1, h.2.2]

/-- An expression whose mapped form is a selection is that selection. -/
theorem CExpr.mapSig_eq_select {c : CExpr S} {ls : List (Fin n)} (h : CExpr.mapSig f c = .select ls) :
    c = .select ls := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.select.injEq] at h
  rw [h]

/-- An expression whose mapped form is an occurrence is an occurrence. -/
theorem CExpr.mapSig_eq_occ {c : CExpr S} {k' : Fin S'.coupons} (h : CExpr.mapSig f c = .occ k') :
    ∃ k, c = .occ k := by
  cases c <;> simp only [CExpr.mapSig, reduceCtorEq] at h
  exact ⟨_, rfl⟩

/-- Mapping the signature keeps a leaf a leaf. -/
theorem isLeafC_mapSig_imp (leafL : ℕ → Bool) {c : CExpr S} (h : isLeafC leafL c = true) :
    isLeafC leafL (CExpr.mapSig f c) = true := by
  unfold isLeafC at h
  split at h
  · simpa [CExpr.mapSig, isLeafC] using h
  · simpa [CExpr.mapSig, isLeafC] using h
  · simp at h

/-- An expression whose mapped form is a leaf is a leaf. -/
theorem isLeafC_of_mapSig (leafL : ℕ → Bool) {c : CExpr S} (h : isLeafC leafL (CExpr.mapSig f c) = true) :
    isLeafC leafL c = true := by
  unfold isLeafC at h
  split at h
  · rename_i heq
    rw [CExpr.mapSig_eq_table f heq]
    simpa [isLeafC] using h
  · rename_i heq
    obtain ⟨a, b, rfl, ha, hb⟩ := CExpr.mapSig_eq_comp f heq
    rw [CExpr.mapSig_eq_table f hb]
    obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := CExpr.mapSig_eq_tensor f ha
    rw [CExpr.mapSig_eq_identity f ha₁]
    obtain ⟨m, e₁, rfl, hm, he₁⟩ := CExpr.mapSig_eq_tensor f ha₂
    rw [CExpr.mapSig_eq_identity f he₁]
    obtain ⟨m₁, m₂, rfl, hm₁, hm₂⟩ := CExpr.mapSig_eq_comp f hm
    obtain ⟨d₁, d₂, rfl, hd₁, hd₂⟩ := CExpr.mapSig_eq_tensor f hm₁
    rw [CExpr.mapSig_eq_identity f hd₂]
    obtain ⟨s₁, r₁, rfl, hs₁, hr₁⟩ := CExpr.mapSig_eq_comp f hd₁
    rw [CExpr.mapSig_eq_select f hs₁]
    obtain ⟨o₁, t₁, rfl, ho₁, ht₁⟩ := CExpr.mapSig_eq_comp f hr₁
    obtain ⟨k, rfl⟩ := CExpr.mapSig_eq_occ f ho₁
    obtain ⟨s₂, i₂, rfl, hs₂, hi₂⟩ := CExpr.mapSig_eq_tensor f ht₁
    rw [CExpr.mapSig_eq_select f hs₂, CExpr.mapSig_eq_identity f hi₂]
    obtain ⟨i₃, q₃, rfl, hi₃, hq₃⟩ := CExpr.mapSig_eq_tensor f hm₂
    rw [CExpr.mapSig_eq_identity f hi₃]
    obtain ⟨cp, i₄, rfl, hcp, hi₄⟩ := CExpr.mapSig_eq_tensor f hq₃
    rw [CExpr.mapSig_eq_cap f hcp, CExpr.mapSig_eq_identity f hi₄]
    simpa [isLeafC] using h
  · simp at h

/-- Mapping the signature does not change being a leaf. -/
theorem isLeafC_mapSig (leafL : ℕ → Bool) (c : CExpr S) :
    isLeafC leafL (CExpr.mapSig f c) = isLeafC leafL c := by
  cases hc : isLeafC leafL c
  · cases h : isLeafC leafL (CExpr.mapSig f c)
    · rfl
    · exact absurd (isLeafC_of_mapSig f leafL h) (by rw [hc]; simp)
  · exact isLeafC_mapSig_imp f leafL hc

/-- Mapping the signature does not change the variable kinds. -/
theorem varKinds_mapSig : ∀ c : CExpr S, CExpr.varKinds (CExpr.mapSig f c) = CExpr.varKinds c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp a b => by simp only [CExpr.mapSig, CExpr.varKinds, varKinds_mapSig a, varKinds_mapSig b]
  | .tensor a b => by simp only [CExpr.mapSig, CExpr.varKinds, varKinds_mapSig a, varKinds_mapSig b]

/-- Mapping the signature does not change the number of variables. -/
theorem nVars_mapSig (c : CExpr S) : nVars (CExpr.mapSig f c) = nVars c := by
  simp only [nVars, varKinds_mapSig]

/-- Mapping the signature does not change the number of tokens. -/
theorem length_tokens_mapSig : ∀ c : CExpr S, (CExpr.mapSig f c).tokens.length = c.tokens.length
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => by simp [CExpr.mapSig, CExpr.tokens]
  | .comp a b => by simp [CExpr.mapSig, CExpr.tokens, length_tokens_mapSig a, length_tokens_mapSig b]
  | .tensor a b => by simp [CExpr.mapSig, CExpr.tokens, length_tokens_mapSig a, length_tokens_mapSig b]

/-- Mapping the signature does not change the input length, when inputs are preserved. -/
theorem inLen_mapSig (hin : ∀ k, S'.input (f k) = S.input k) (ws : WordProgram) :
    ∀ c : CExpr S, inLen ws (CExpr.mapSig f c) = inLen ws c
  | .occ k => by simp [CExpr.mapSig, inLen, hin]
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp a _ => by simp only [CExpr.mapSig, inLen, inLen_mapSig hin ws a]
  | .tensor a b => by simp only [CExpr.mapSig, inLen, inLen_mapSig hin ws a, inLen_mapSig hin ws b]

/-- Mapping the signature does not change the output length, when outputs are preserved. -/
theorem outLenC_mapSig (hout : ∀ k, S'.output (f k) = S.output k) (ws : WordProgram) :
    ∀ c : CExpr S, outLenC ws (CExpr.mapSig f c) = outLenC ws c
  | .occ k => by simp [CExpr.mapSig, outLenC, hout]
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp _ b => by simp only [CExpr.mapSig, outLenC, outLenC_mapSig hout ws b]
  | .tensor a b => by simp only [CExpr.mapSig, outLenC, outLenC_mapSig hout ws a, outLenC_mapSig hout ws b]

/-- Mapping the signature does not change being a strip. -/
theorem isStripC_mapSig (stripL : ℕ → Bool) (c : CExpr S) :
    isStripC stripL (CExpr.mapSig f c) = isStripC stripL c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨g, h⟩ | _
  all_goals try rfl
  rcases g with _ | _ | ⟨l, s, t⟩ | _ | _ | _ | _ | _ | _
  all_goals try rfl
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | ⟨i₁, h'⟩
  all_goals try rfl
  rcases i₁ with _ | _ | _ | q | _ | _ | _ | _ | _
  all_goals try rfl
  rcases h' with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, i₂⟩
  all_goals try rfl
  rcases i₂ with _ | _ | _ | q₂ | _ | _ | _ | _ | _
  all_goals rfl

/-- Mapping the signature does not change the occurrence read test, when the carried coupons agree. -/
theorem occReadNode_mapSig {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool}
    (hc : ∀ k, carries' (f k) = carries k) (a b : CExpr S) :
    occReadNode carries' (CExpr.mapSig f a) (CExpr.mapSig f b) = occReadNode carries a b := by
  cases a <;> cases b <;> simp [CExpr.mapSig, occReadNode, hc]

/-- Mapping the signature does not change the core kind. -/
theorem coreKind_mapSig (localL stripL leafL : ℕ → Bool) (c : CExpr S) :
    coreKind localL stripL leafL (CExpr.mapSig f c) = coreKind localL stripL leafL c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩ | ⟨a, b⟩
  all_goals try rfl
  · rcases a with _ | _ | ⟨l, s, t⟩ | _ | _ | _ | _ | _ | _
    · simp only [CExpr.mapSig, coreKind]
      rw [← isLeafC_mapSig f leafL (.comp (.occ _) b)]
      rfl
    · simp only [CExpr.mapSig, coreKind]
      rw [← isLeafC_mapSig f leafL (.comp (.read _) b)]
      rfl
    · simp only [CExpr.mapSig, coreKind]
      rw [← isStripC_mapSig f stripL (.comp (.table l s t) b)]
      rfl
    all_goals
      simp only [coreKind]
      rw [← isLeafC_mapSig f leafL]
      rfl
  · rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases b with _ | _ | _ | _ | _ | _ | _ | _ | ⟨b₁, b₂⟩ <;> try rfl
    all_goals rcases b₂ with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Mapping the signature along an injective map is injective. -/
theorem CExpr.mapSig_injective (hf : Function.Injective f) : Function.Injective (CExpr.mapSig f) := by
  intro a
  induction a with
  | occ k => intro b h; cases b <;> simp_all [CExpr.mapSig, hf.eq_iff]
  | read _ => intro b h; cases b <;> simp_all [CExpr.mapSig]
  | table _ _ _ => intro b h; cases b <;> simp_all [CExpr.mapSig]
  | identity _ => intro b h; cases b <;> simp_all [CExpr.mapSig]
  | cup _ => intro b h; cases b <;> simp_all [CExpr.mapSig]
  | cap _ => intro b h; cases b <;> simp_all [CExpr.mapSig]
  | select _ => intro b h; cases b <;> simp_all [CExpr.mapSig]
  | comp a₁ a₂ ih₁ ih₂ =>
      intro b h
      cases b <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.comp.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
  | tensor a₁ a₂ ih₁ ih₂ =>
      intro b h
      cases b <;> simp only [CExpr.mapSig, reduceCtorEq, CExpr.tensor.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]

/-- Mapping the signature does not change the evaluated visits, when the carried coupons agree. -/
theorem evalVisits_mapSig {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool}
    (hc : ∀ k, carries' (f k) = carries k) (leafL : ℕ → Bool) :
    ∀ c : CExpr S, evalVisits carries' (isLeafC leafL) (CExpr.mapSig f c) = evalVisits carries (isLeafC leafL) c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp a b => by
      have e := isLeafC_mapSig f leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      simp only [CExpr.mapSig, evalVisits, e, occReadNode_mapSig f hc, evalVisits_mapSig hc leafL a,
        evalVisits_mapSig hc leafL b]
  | .tensor a b => by
      simp only [CExpr.mapSig, evalVisits, evalVisits_mapSig hc leafL a, evalVisits_mapSig hc leafL b]

/-- **A function of the expressions read on the mapped expressions**: at the map of an expression, the value at the
expression; elsewhere the value at the empty reader layer. -/
def pushSig {α : Type} (g : CExpr S → α) (c' : CExpr S') : α :=
  @dite _ (∃ c, CExpr.mapSig f c = c') (Classical.propDecidable _) (fun h => g h.choose) (fun _ => g (.select []))

/-- Pushing a function along an injective signature map recovers it on mapped expressions. -/
theorem pushSig_mapSig (hf : Function.Injective f) {α : Type} (g : CExpr S → α) (c : CExpr S) :
    pushSig f g (CExpr.mapSig f c) = g c := by
  unfold pushSig
  split
  · rename_i h
    exact congrArg g (CExpr.mapSig_injective f hf h.choose_spec)
  · rename_i h
    exact absurd ⟨c, rfl⟩ h

section Visits

variable {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (leafL : ℕ → Bool) {V V' : Type} {node : V → CExpr S} {armCL armCR armTL armTR : V → CExpr S → CExpr S → V}
  {node' : V' → CExpr S'} {armCL' armCR' armTL' armTR' : V' → CExpr S' → CExpr S' → V'} {φ : V → V'}
  (hnode : ∀ v, node' (φ v) = CExpr.mapSig f (node v))
  (hCL : ∀ v a b, armCL' (φ v) (CExpr.mapSig f a) (CExpr.mapSig f b) = φ (armCL v a b))
  (hCR : ∀ v a b, armCR' (φ v) (CExpr.mapSig f a) (CExpr.mapSig f b) = φ (armCR v a b))
  (hTL : ∀ v a b, armTL' (φ v) (CExpr.mapSig f a) (CExpr.mapSig f b) = φ (armTL v a b))
  (hTR : ∀ v a b, armTR' (φ v) (CExpr.mapSig f a) (CExpr.mapSig f b) = φ (armTR v a b))

include hc in
/-- Mapping the signature does not change the island test. -/
theorem islandTest_mapSig (a b : CExpr S) :
    (isLeafC leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) ||
        occReadNode carries' (CExpr.mapSig f a) (CExpr.mapSig f b)) =
      (isLeafC leafL (.comp a b) || occReadNode carries a b) := by
  have e := isLeafC_mapSig f leafL (.comp a b)
  simp only [CExpr.mapSig] at e
  rw [e, occReadNode_mapSig f hc]

include hc hnode hCL hCR hTL hTR in
/-- **The visits reached with the coupons mapped are the maps of the visits reached.** -/
theorem walkVisits_mapSig {v₀ v : V}
    (h : WalkVisits carries (isLeafC leafL) node armCL armCR armTL armTR v₀ v) :
    WalkVisits carries' (isLeafC leafL) node' armCL' armCR' armTL' armTR' (φ v₀) (φ v) := by
  induction h with
  | root => exact .root
  | @compL v a b _ hn hi ih =>
      rw [← hCL]
      exact .compL ih (by rw [hnode, hn]; rfl) (by rw [islandTest_mapSig f hc leafL]; exact hi)
  | @compR v a b _ hn hi ih =>
      rw [← hCR]
      exact .compR ih (by rw [hnode, hn]; rfl) (by rw [islandTest_mapSig f hc leafL]; exact hi)
  | @tensorL v a b _ hn ih =>
      rw [← hTL]
      exact .tensorL ih (by rw [hnode, hn]; rfl)
  | @tensorR v a b _ hn ih =>
      rw [← hTR]
      exact .tensorR ih (by rw [hnode, hn]; rfl)

include hc hnode hCL hCR hTL hTR in
/-- **Every visit reached with the coupons mapped is the map of a visit reached.** -/
theorem walkVisits_of_mapSig {v₀ : V} {w : V'}
    (h : WalkVisits carries' (isLeafC leafL) node' armCL' armCR' armTL' armTR' (φ v₀) w) :
    ∃ v, w = φ v ∧ WalkVisits carries (isLeafC leafL) node armCL armCR armTL armTR v₀ v := by
  induction h with
  | root => exact ⟨v₀, rfl, .root⟩
  | @compL w a' b' _ hn hi ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      rw [hnode] at hn
      obtain ⟨a, b, hab, rfl, rfl⟩ := CExpr.mapSig_eq_comp f hn
      refine ⟨_, hCL v a b, .compL hv hab ?_⟩
      rw [← islandTest_mapSig f hc leafL]
      exact hi
  | @compR w a' b' _ hn hi ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      rw [hnode] at hn
      obtain ⟨a, b, hab, rfl, rfl⟩ := CExpr.mapSig_eq_comp f hn
      refine ⟨_, hCR v a b, .compR hv hab ?_⟩
      rw [← islandTest_mapSig f hc leafL]
      exact hi
  | @tensorL w a' b' _ hn ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      rw [hnode] at hn
      obtain ⟨a, b, hab, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hn
      exact ⟨_, hTL v a b, .tensorL hv hab⟩
  | @tensorR w a' b' _ hn ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      rw [hnode] at hn
      obtain ⟨a, b, hab, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hn
      exact ⟨_, hTR v a b, .tensorR hv hab⟩

end Visits

section Walk

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) {inProgram outP : CExpr S → H} {inP' outP' : CExpr S' → H}
  (hinP : ∀ c, inP' (CExpr.mapSig f c) = inProgram c) (houtP : ∀ c, outP' (CExpr.mapSig f c) = outP c)

include hinP houtP in
/-- Mapping the signature does not change the top of the core. -/
theorem topCL_mapSig : ∀ (c : CExpr S) (y : List (Fin d)) (ρ : H),
    topCL code act inP' outP' (CExpr.mapSig f c) y ρ = topCL code act inProgram outP c y ρ
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .select _, _, _ => rfl
  | .comp a b, y, ρ => by
      simp only [CExpr.mapSig, topCL, topCL_mapSig a, topCL_mapSig b, nVars_mapSig, houtP]
  | .tensor a b, y, ρ => by
      simp only [CExpr.mapSig, topCL, topCL_mapSig a, topCL_mapSig b, nVars_mapSig, houtP, hinP]

variable {n' : ℕ} {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (ws : WordProgram) (AL : LiftSelAlg n readers R.Perms H mv)
  {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel} {HoutL' : CExpr S' → List (Fin d) → ℕ → H → AL.Sel →
    AL.Sel}
  (hHout : ∀ c, HoutL' (CExpr.mapSig f c) = HoutL c) (hin : ∀ k, S'.input (f k) = S.input k)

include hinP houtP hHout hin in
/-- Mapping the signature does not change the outer output. -/
theorem outOL_mapSig : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel),
    outOL code act inP' outP' ws AL HoutL' (CExpr.mapSig f c) y off ρ σ =
      outOL code act inProgram outP ws AL HoutL c y off ρ σ
  | .occ _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .read _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .table _ _ _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .identity _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .cup _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .cap _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .select _, _, _, _, _ => by simp only [CExpr.mapSig, outOL]; rw [← hHout]; rfl
  | .comp a b, y, off, ρ, σ => by
      simp only [CExpr.mapSig, outOL, outOL_mapSig a, outOL_mapSig b, nVars_mapSig, nWord_mapSig]
  | .tensor a b, y, off, ρ, σ => by
      simp only [CExpr.mapSig, outOL, outOL_mapSig a, outOL_mapSig b, nVars_mapSig, nWord_mapSig, houtP, hinP,
        inLen_mapSig f hin, topCL_mapSig f code act hinP houtP]

end Walk

section Probe

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
  {inProgram outP : CExpr S → H} {inP' outP' : CExpr S' → H}
  (hinP : ∀ c, inP' (CExpr.mapSig f c) = inProgram c) (houtP : ∀ c, outP' (CExpr.mapSig f c) = outP c)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (P : ProbeTables M hsize Λ val)
  {isLocal isStripP : CExpr S → Bool} {isLocal' isStripP' : CExpr S' → Bool}
  (hloc : ∀ c, isLocal' (CExpr.mapSig f c) = isLocal c) (hstr : ∀ c, isStripP' (CExpr.mapSig f c) = isStripP c)
  {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {LH' : CExpr S' → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {SH' : CExpr S' → CExpr S' → CExpr S' → CExpr S' → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {PH' : CExpr S' → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  (hLH : ∀ c, LH' (CExpr.mapSig f c) = LH c)
  (hSH : ∀ a b c e, SH' (CExpr.mapSig f a) (CExpr.mapSig f b) (CExpr.mapSig f c) (CExpr.mapSig f e) = SH a b c e)
  (hPH : ∀ c, PH' (CExpr.mapSig f c) = PH c) (hout : ∀ k, S'.output (f k) = S.output k)

include hinP houtP hloc hstr hLH hSH hPH hout in
/-- **The probe evaluator at the lifts reads a mapped expression as the expression**, with handles and tests agreeing
on the mapped expressions. -/
theorem evalPL_mapSig : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (sv : AL.Sel)
    (col : Fin M.blocks),
    evalPL code act inP' outP' ws AL P isLocal' isStripP' LH' SH' PH' (CExpr.mapSig f c) y off ρ h s sv col =
      evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH c y off ρ h s sv col
  | .tensor a b, y, off, ρ, h, s, sv, col => by
      simp only [CExpr.mapSig]
      rw [evalPL_tensor, evalPL_tensor]
      simp only [evalPL_mapSig a, evalPL_mapSig b, nVars_mapSig, nWord_mapSig, houtP, hinP, outLenC_mapSig f hout,
        topCL_mapSig f code act hinP houtP]
  | .comp a b, y, off, ρ, h, s, sv, col => by
      simp only [CExpr.mapSig]
      by_cases hl : isLocal a = true
      · rw [evalPL_comp_local _ _ (by rw [hloc]; exact hl), evalPL_comp_local _ _ hl, hLH, evalPL_mapSig b,
          nVars_mapSig, nWord_mapSig]
      · have hl' : isLocal a = false := by simpa using hl
        by_cases hst : ∃ i₁ C i₂, b = .tensor i₁ (.tensor C i₂) ∧ isStripP (.comp a b) = true
        · obtain ⟨i₁, C, i₂, rfl, hs⟩ := hst
          have hs' : isStripP' (.comp (CExpr.mapSig f a) (.tensor (CExpr.mapSig f i₁)
              (.tensor (CExpr.mapSig f C) (CExpr.mapSig f i₂)))) = true := by
            have e := hstr (.comp a (.tensor i₁ (.tensor C i₂)))
            simp only [CExpr.mapSig] at e
            rw [e]; exact hs
          simp only [CExpr.mapSig]
          rw [evalPL_strip _ _ _ _ (by rw [hloc]; exact hl') hs', evalPL_strip _ _ _ _ hl' hs, hSH]
          congr 1
          funext c₁
          rw [evalPL_mapSig C, nVars_mapSig, nVars_mapSig, nVars_mapSig, nWord_mapSig, nWord_mapSig, houtP,
            outLenC_mapSig f hout, outLenC_mapSig f hout]
        · have hleaf : ProbeLeaf isLocal isStripP (.comp a b) := by
            refine ⟨hl', fun i₁ C i₂ hb => ?_⟩
            by_contra hc
            exact hst ⟨i₁, C, i₂, hb, by simpa using hc⟩
          have hleaf' : ProbeLeaf isLocal' isStripP' (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) := by
            refine ⟨by rw [hloc]; exact hl', fun i₁' C' i₂' hb' => ?_⟩
            obtain ⟨i₁, b₂, rfl, rfl, hb₂⟩ := CExpr.mapSig_eq_tensor f hb'
            obtain ⟨C, i₂, rfl, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hb₂
            have e := hstr (.comp a (.tensor i₁ (.tensor C i₂)))
            simp only [CExpr.mapSig] at e ⊢
            rw [e]
            exact hleaf.2 i₁ C i₂ rfl
          rw [evalPL_leaf _ hleaf', evalPL_leaf _ hleaf]
          have e := hPH (.comp a b)
          simp only [CExpr.mapSig] at e
          rw [e]
  | .occ k, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]
  | .read a, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]
  | .table l a b, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]
  | .identity w, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]
  | .cup w, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]
  | .cap w, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]
  | .select ls, y, off, ρ, h, s, sv, col => by
      show PH' (CExpr.mapSig f _) y off ρ h s sv col = PH _ y off ρ h s sv col
      rw [hPH]

end Probe

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

section CoreWalks

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type}
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}

/-- **The walk of a core with its coupons mapped**: the same codes, actions, word program and selection algebras, and
the permutations and the output handles read at the mapped expressions. -/
def CoreWalk.mapSig (Wk : CoreWalk R S H d mv Z) : CoreWalk R S' H d mv Z where
  code := Wk.code
  act := Wk.act
  inProgram := pushSig f Wk.inProgram
  outP := pushSig f Wk.outP
  ws := Wk.ws
  AL := Wk.AL
  HoutL := fun z => pushSig f (Wk.HoutL z)

variable (Wk : CoreWalk R S H d mv Z)

/-- **A visit with its node mapped.** -/
def CoreVisit.mapSig (v : CoreVisit.Of Wk) : CoreVisit.Of (Wk.mapSig f) :=
  ⟨⟨CExpr.mapSig f v.row.node, v.row.off, v.row.ρ, v.row.y, v.row.σ⟩, v.s, v.tw, v.sv⟩

variable {f} (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

/-- Mapping the signature keeps the code of the walk. -/
@[simp] theorem CoreWalk.mapSig_code : (Wk.mapSig f).code = Wk.code := rfl
/-- Mapping the signature keeps the action of the walk. -/
@[simp] theorem CoreWalk.mapSig_act : (Wk.mapSig f).act = Wk.act := rfl
/-- Mapping the signature keeps the words of the walk. -/
@[simp] theorem CoreWalk.mapSig_ws : (Wk.mapSig f).ws = Wk.ws := rfl
/-- Mapping the signature keeps the alphabet of the walk. -/
@[simp] theorem CoreWalk.mapSig_AL : (Wk.mapSig f).AL = Wk.AL := rfl

include hf in
/-- Mapping the signature keeps the input permutations of the walk. -/
theorem CoreWalk.mapSig_inP (c : CExpr S) : (Wk.mapSig f).inProgram (CExpr.mapSig f c) = Wk.inProgram c :=
  pushSig_mapSig f hf Wk.inProgram c

include hf in
/-- Mapping the signature keeps the output permutations of the walk. -/
theorem CoreWalk.mapSig_outP (c : CExpr S) : (Wk.mapSig f).outP (CExpr.mapSig f c) = Wk.outP c :=
  pushSig_mapSig f hf Wk.outP c

include hf in
/-- Mapping the signature keeps the output hypothesis of the walk. -/
theorem CoreWalk.mapSig_HoutL (z : Z) (c : CExpr S) :
    (Wk.mapSig f).HoutL z (CExpr.mapSig f c) = Wk.HoutL z c :=
  pushSig_mapSig f hf (Wk.HoutL z) c

include hf in
/-- Mapping visits along the signature map is injective. -/
theorem CoreVisit.mapSig_injective : Function.Injective (CoreVisit.mapSig f Wk) := by
  rintro ⟨⟨c₁, o₁, ρ₁, y₁, σ₁⟩, s₁, t₁, v₁⟩ ⟨⟨c₂, o₂, ρ₂, y₂, σ₂⟩, s₂, t₂, v₂⟩ h
  have hc : CExpr.mapSig f c₁ = CExpr.mapSig f c₂ := congrArg (fun v => v.row.node) h
  have hc' := CExpr.mapSig_injective f hf hc
  subst hc'
  simp only [CoreVisit.mapSig] at h
  cases h
  rfl

/-- Mapping visits commutes with the left arm of a composite. -/
theorem CoreVisit.mapSig_armCL (v : CoreVisit.Of Wk) (a b : CExpr S) :
    CoreVisit.armCL (Wk.mapSig f) (CoreVisit.mapSig f Wk v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSig f Wk (CoreVisit.armCL Wk v a b) := by
  simp only [CoreVisit.armCL, RowVisit.compL, CoreVisit.mapSig, nVars_mapSig]

variable [Group H] in
include hf hin in
/-- Mapping visits commutes with the right arm of a composite. -/
theorem CoreVisit.mapSig_armCR (v : CoreVisit.Of Wk) (a b : CExpr S) :
    CoreVisit.armCR (Wk.mapSig f) (CoreVisit.mapSig f Wk v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSig f Wk (CoreVisit.armCR Wk v a b) := by
  simp only [CoreVisit.armCR, RowVisit.compR, CoreVisit.mapSig, nVars_mapSig, nWord_mapSig, Wk.mapSig_inP hf]
  congr 2
  funext z
  exact outOL_mapSig f Wk.code Wk.act (Wk.mapSig_inP hf) (Wk.mapSig_outP hf) Wk.ws (Wk.AL z) (Wk.mapSig_HoutL hf z)
    hin a _ _ _ _

variable [Group H] in
include hf hin hout in
/-- Mapping visits commutes with the left arm of a tensor. -/
theorem CoreVisit.mapSig_armTL (v : CoreVisit.Of Wk) (a b : CExpr S) :
    CoreVisit.armTL (Wk.mapSig f) (CoreVisit.mapSig f Wk v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSig f Wk (CoreVisit.armTL Wk v a b) := by
  simp only [CoreVisit.armTL, RowVisit.tensorL, CoreVisit.mapSig, nVars_mapSig, Wk.mapSig_inP hf,
    Wk.mapSig_outP hf, inLen_mapSig f hin, outLenC_mapSig f hout, CoreWalk.mapSig_code, CoreWalk.mapSig_act,
    CoreWalk.mapSig_ws, CoreWalk.mapSig_AL, topCL_mapSig f Wk.code Wk.act (Wk.mapSig_inP hf) (Wk.mapSig_outP hf)]
  rfl

/-- Mapping visits commutes with the right arm of a tensor. -/
theorem CoreVisit.mapSig_armTR (v : CoreVisit.Of Wk) (a b : CExpr S) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    CoreVisit.armTR (Wk.mapSig f) (CoreVisit.mapSig f Wk v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSig f Wk (CoreVisit.armTR Wk v a b) := by
  simp only [CoreVisit.armTR, RowVisit.tensorR, CoreVisit.mapSig, nVars_mapSig, nWord_mapSig, inLen_mapSig f hin,
    outLenC_mapSig f hout]
  rfl

end CoreWalks


section Evals

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {Wk : CoreWalk R S H d mv Z}

/-- **The probe evaluator of a core with its coupons mapped**: the same probe tables, and the tests and the handles
read at the mapped expressions. -/
def CoreEval.mapSig (Ev : CoreEval Wk M hsize Λ val) : CoreEval (Wk.mapSig f) M hsize Λ val where
  P := Ev.P
  isLocal := pushSig f Ev.isLocal
  isStripP := pushSig f Ev.isStripP
  LH := fun z => pushSig f (Ev.LH z)
  SH := fun z a b c e => pushSig f (fun a₀ => pushSig f (fun b₀ => pushSig f (fun c₀ => pushSig f
    (fun e₀ => Ev.SH z a₀ b₀ c₀ e₀) e) c) b) a
  PH := fun z => pushSig f (Ev.PH z)

variable (Ev : CoreEval Wk M hsize Λ val) {f} (hf : Function.Injective f)
  (hout : ∀ k, S'.output (f k) = S.output k)

/-- Mapping the signature keeps the predicate of the evaluation. -/
@[simp] theorem CoreEval.mapSig_P : (Ev.mapSig f).P = Ev.P := rfl

variable [Group H]

include hf hout in
/-- Mapping the signature does not change the evaluation. -/
theorem CoreEval.mapSig_eval (z : Z) (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
    (sv : (Wk.AL z).Sel) (col : Fin M.blocks) :
    (Ev.mapSig f).eval z (CExpr.mapSig f c) y off ρ h s sv col = Ev.eval z c y off ρ h s sv col :=
  evalPL_mapSig f Wk.code Wk.act (Wk.mapSig_inP hf) (Wk.mapSig_outP hf) Wk.ws (Wk.AL z) Ev.P
    (pushSig_mapSig f hf Ev.isLocal) (pushSig_mapSig f hf Ev.isStripP) (pushSig_mapSig f hf (Ev.LH z))
    (fun a b c e => by
      simp only [CoreEval.mapSig]
      rw [pushSig_mapSig f hf, pushSig_mapSig f hf, pushSig_mapSig f hf]
      exact pushSig_mapSig f hf (fun e₀ => Ev.SH z a b c e₀) e)
    (pushSig_mapSig f hf (Ev.PH z)) hout c y off ρ h s sv col

include hf hout in
/-- Mapping visits does not change their entries. -/
theorem CoreVisit.mapSig_entryOf (v : CoreVisit.Of Wk) (z : Z) (col : Fin M.blocks) :
    CoreVisit.entryOf (Wk.mapSig f) (Ev.mapSig f) (CoreVisit.mapSig f Wk v) z col = CoreVisit.entryOf Wk Ev v z col :=
  Ev.mapSig_eval hf hout z v.row.node _ _ _ _ _ _ _

include hf hout in
/-- Mapping visits does not change whether their entries are nonzero. -/
theorem CoreVisit.mapSig_entryNZ (ok : H → Fin M.blocks → Prop) (D : Z → Prop) (v : CoreVisit.Of Wk)
    (col : Fin M.blocks) (z : Z) :
    CoreVisit.entryNZ (Wk.mapSig f) (Ev.mapSig f) ok D (CoreVisit.mapSig f Wk v) col z ↔
      CoreVisit.entryNZ Wk Ev ok D v col z := by
  unfold CoreVisit.entryNZ
  rw [CoreVisit.mapSig_entryOf Ev hf hout]
  rfl

end Evals


section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (leafL : ℕ → Bool)

include hf hin hout hc in
/-- Reached visits map to reached visits. -/
theorem CoreReached.mapSig {u₀ v : CoreVisit.Of Wk} (h : CoreReached Wk leafL carries u₀ v) :
    CoreReached (Wk.mapSig f) leafL carries' (CoreVisit.mapSig f Wk u₀) (CoreVisit.mapSig f Wk v) :=
  walkVisits_mapSig f hc leafL (node := fun v : CoreVisit.Of Wk => v.row.node)
    (node' := fun v : CoreVisit.Of (Wk.mapSig f) => v.row.node) (φ := CoreVisit.mapSig f Wk) (fun _ => rfl)
    (CoreVisit.mapSig_armCL Wk) (CoreVisit.mapSig_armCR Wk hf hin)
    (CoreVisit.mapSig_armTL Wk hf hin hout) (fun v a b => CoreVisit.mapSig_armTR Wk v a b hin hout) h

include hf hin hout hc in
/-- A visit reached from a mapped visit is a mapped reached visit. -/
theorem CoreReached.of_mapSig {u₀ : CoreVisit.Of Wk} {w : CoreVisit.Of (Wk.mapSig f)}
    (h : CoreReached (Wk.mapSig f) leafL carries' (CoreVisit.mapSig f Wk u₀) w) :
    ∃ v, w = CoreVisit.mapSig f Wk v ∧ CoreReached Wk leafL carries u₀ v :=
  walkVisits_of_mapSig f hc leafL (node := fun v : CoreVisit.Of Wk => v.row.node)
    (node' := fun v : CoreVisit.Of (Wk.mapSig f) => v.row.node) (φ := CoreVisit.mapSig f Wk) (fun _ => rfl)
    (CoreVisit.mapSig_armCL Wk) (CoreVisit.mapSig_armCR Wk hf hin)
    (CoreVisit.mapSig_armTL Wk hf hin hout) (fun v a b => CoreVisit.mapSig_armTR Wk v a b hin hout) h

/-- A pair of a visit with its first token and the index of its first definition, with the visit mapped. -/
def coreAtMapSig (p : CoreVisit.Of Wk × ℕ × ℕ) : CoreVisit.Of (Wk.mapSig f) × ℕ × ℕ :=
  (CoreVisit.mapSig f Wk p.1, p.2.1, p.2.2)

include hf hin hout hc in
/-- Reached cores map to reached cores. -/
theorem CoreReachedAt.mapSig (nC : ℕ) {p₀ p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries p₀ p) :
    CoreReachedAt (Wk.mapSig f) (Ev.mapSig f) leafL nC carries' (coreAtMapSig p₀) (coreAtMapSig p) :=
  walkVisits_mapSig f hc leafL (node := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (node' := fun p : CoreVisit.Of (Wk.mapSig f) × ℕ × ℕ => p.1.row.node) (φ := coreAtMapSig) (fun _ => rfl)
    (fun p a b => by simp only [coreAtMapSig, CoreVisit.atCL, CoreVisit.mapSig_armCL Wk])
    (fun p a b => by
      simp only [coreAtMapSig, CoreVisit.atCR, CoreVisit.mapSig_armCR Wk hf hin, length_tokens_mapSig,
        evalVisits_mapSig f hc leafL, CoreEval.mapSig_P])
    (fun p a b => by simp only [coreAtMapSig, CoreVisit.atTL, CoreVisit.mapSig_armTL Wk hf hin hout])
    (fun p a b => by
      simp only [coreAtMapSig, CoreVisit.atTR, CoreVisit.mapSig_armTR Wk _ a b hin hout, length_tokens_mapSig,
        evalVisits_mapSig f hc leafL, CoreEval.mapSig_P]) h

include hf hin hout hc in
/-- A core reached from a mapped core is a mapped reached core. -/
theorem CoreReachedAt.of_mapSig (nC : ℕ) {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {w : CoreVisit.Of (Wk.mapSig f) × ℕ × ℕ}
    (h : CoreReachedAt (Wk.mapSig f) (Ev.mapSig f) leafL nC carries' (coreAtMapSig p₀) w) :
    ∃ p, w = coreAtMapSig p ∧ CoreReachedAt Wk Ev leafL nC carries p₀ p :=
  walkVisits_of_mapSig f hc leafL (node := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (node' := fun p : CoreVisit.Of (Wk.mapSig f) × ℕ × ℕ => p.1.row.node) (φ := coreAtMapSig) (fun _ => rfl)
    (fun p a b => by simp only [coreAtMapSig, CoreVisit.atCL, CoreVisit.mapSig_armCL Wk])
    (fun p a b => by
      simp only [coreAtMapSig, CoreVisit.atCR, CoreVisit.mapSig_armCR Wk hf hin, length_tokens_mapSig,
        evalVisits_mapSig f hc leafL, CoreEval.mapSig_P])
    (fun p a b => by simp only [coreAtMapSig, CoreVisit.atTL, CoreVisit.mapSig_armTL Wk hf hin hout])
    (fun p a b => by
      simp only [coreAtMapSig, CoreVisit.atTR, CoreVisit.mapSig_armTR Wk _ a b hin hout, length_tokens_mapSig,
        evalVisits_mapSig f hc leafL, CoreEval.mapSig_P]) h

end Reached


section Native

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

include hf in
/-- Mapping visits does not change their top. -/
theorem CoreVisit.mapSig_topOf (v : CoreVisit.Of Wk) (z : Fin N → Fin q) :
    CoreVisit.topOf (Wk.mapSig f) (CoreVisit.mapSig f Wk v) z = CoreVisit.topOf Wk v z :=
  topCL_mapSig f Wk.code Wk.act (Wk.mapSig_inP hf) (Wk.mapSig_outP hf) v.row.node _ _

include hf hout in
/-- Mapping visits does not change their direction labels. -/
theorem dirLabel_mapSig (v : CoreVisit.Of Wk) (col : Fin M.blocks) (z : Fin N → Fin q) :
    dirLabel (Wk.mapSig f) (Ev.mapSig f) (CoreVisit.mapSig f Wk v) col z = dirLabel Wk Ev v col z := by
  unfold dirLabel
  rw [CoreVisit.mapSig_entryOf Ev hf hout, CoreVisit.mapSig_topOf hf]
  rcases CoreVisit.entryOf Wk Ev v z col with _ | _ | ⟨_, _⟩ <;> rfl

include hf hin hout in
/-- Mapping visits commutes with the strip child. -/
theorem CoreVisit.mapSig_stripChild (v : CoreVisit.Of Wk) :
    CoreVisit.stripChild (Wk.mapSig f) (CoreVisit.mapSig f Wk v) = CoreVisit.mapSig f Wk (CoreVisit.stripChild Wk
      v) := by
  obtain ⟨⟨c, off, ρ, y, σ⟩, s, tw, sv⟩ := v
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩
  all_goals try rfl
  rcases a with _ | _ | _ | w₁ | _ | _ | _ | _ | _
  all_goals rcases b with _ | _ | _ | w₂ | _ | _ | _ | _ | ⟨C, e⟩
  all_goals try first
    | rfl
    | exact CoreVisit.mapSig_armTL Wk hf hin hout ⟨⟨_, off, ρ, y, σ⟩, s, tw, sv⟩ _ (.identity w₂)
    | exact CoreVisit.mapSig_armTL Wk hf hin hout ⟨⟨_, off, ρ, y, σ⟩, s, tw, sv⟩ (.identity w₁) (.identity w₂)
  all_goals (try rcases e with _ | _ | _ | w₂ | _ | _ | _ | _ | _)
  all_goals try rfl
  show CoreVisit.armTL (Wk.mapSig f) (CoreVisit.armTR (Wk.mapSig f) (CoreVisit.mapSig f Wk _)
    (CExpr.mapSig f (.identity w₁)) (CExpr.mapSig f (.tensor C (.identity w₂)))) (CExpr.mapSig f C)
    (CExpr.mapSig f (.identity w₂)) = _
  rw [CoreVisit.mapSig_armTR Wk _ _ _ hin hout, CoreVisit.mapSig_armTL Wk hf hin hout]
  rfl

end Native


section NativeT

open SymPlGH.Core (LabelCongruence)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool}
  {op : Fin q → Fin q → Fin q → Fin q} {nC : ℕ} {cls : H → Fin M.blocks → Option (Fin nC)}

/-- **A map of coupon signatures keeps the nodes read by the evaluator at their own entries.** -/
theorem coreEntryKind_mapSig (localL stripL leafL : ℕ → Bool) (c : CExpr S) :
    CoreEntryKind localL stripL leafL (CExpr.mapSig f c) ↔ CoreEntryKind localL stripL leafL c := by
  unfold CoreEntryKind
  rw [coreKind_mapSig f localL stripL leafL c]

include hf hout in
/-- Mapping visits does not change the nonzero test of their entries. -/
theorem CoreVisit.mapSig_entryNZ_eq (v : CoreVisit.Of Wk) (col : Fin M.blocks) :
    CoreVisit.entryNZ (Wk.mapSig f) (Ev.mapSig f) ok D (CoreVisit.mapSig f Wk v) col =
      CoreVisit.entryNZ Wk Ev ok D v col :=
  funext fun z => propext (CoreVisit.mapSig_entryNZ Ev hf hout ok D v col z)

include hf hin hout hc in
/-- **The facts of the pair test at the enlarged ports pass from the walk with the coupons mapped**, with the column
map and the diagonal read at the mapped visits. -/
theorem CoreNative.of_mapSig {u₀ : CoreVisit.Of Wk}
    {colMap : CoreVisit.Of (Wk.mapSig f) → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of (Wk.mapSig f) → (Fin N → Fin q) → Prop}
    (Hn : CoreNative (Wk.mapSig f) (Ev.mapSig f) ok D localL stripL leafL carries' op cls colMap dg
      (CoreVisit.mapSig f Wk u₀)) :
    CoreNative Wk Ev ok D localL stripL leafL carries op cls (fun v => colMap (CoreVisit.mapSig f Wk v))
      (fun v => dg (CoreVisit.mapSig f Wk v)) u₀ where
  closed v hv col := by
    rw [← CoreVisit.mapSig_entryNZ_eq hf hout]
    exact Hn.closed _ ⟨CoreReached.mapSig hf hin hout hc leafL hv.1,
      (coreEntryKind_mapSig (f := f) localL stripL leafL v.row.node).2 hv.2⟩ col
  congruent v hv col := by
    rw [← CoreVisit.mapSig_entryNZ_eq hf hout]
    have e : dirLabel Wk Ev v col = dirLabel (Wk.mapSig f) (Ev.mapSig f) (CoreVisit.mapSig f Wk v) col :=
      funext fun z => (dirLabel_mapSig Ev hf hout v col z).symm
    rw [e]
    exact Hn.congruent _ ⟨CoreReached.mapSig hf hin hout hc leafL hv.1,
      (coreEntryKind_mapSig (f := f) localL stripL leafL v.row.node).2 hv.2⟩ col
  classConst v hv b b' hb hs := by
    rw [← CoreVisit.mapSig_entryNZ_eq hf hout, ← CoreVisit.mapSig_entryNZ_eq hf hout]
    exact Hn.classConst _ ⟨CoreReached.mapSig hf hin hout hc leafL hv.1,
      (coreEntryKind_mapSig (f := f) localL stripL leafL v.row.node).2 hv.2⟩ b b' hb hs
  childKind v hv hk := by
    have hk' : coreKind localL stripL leafL (CoreVisit.mapSig f Wk v).row.node = .outer ∨
        coreKind localL stripL leafL (CoreVisit.mapSig f Wk v).row.node = .inner := by
      show coreKind localL stripL leafL (CExpr.mapSig f v.row.node) = .outer ∨
        coreKind localL stripL leafL (CExpr.mapSig f v.row.node) = .inner
      rw [coreKind_mapSig f localL stripL leafL v.row.node]
      exact hk
    have h := Hn.childKind _ (CoreReached.mapSig hf hin hout hc leafL hv) hk'
    rw [CoreVisit.mapSig_stripChild hf hin hout] at h
    exact (coreEntryKind_mapSig (f := f) localL stripL leafL (CoreVisit.stripChild Wk v).row.node).1 h
  strip v a b hv hn hk col z := by
    have hn' : (CoreVisit.mapSig f Wk v).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f v.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := Hn.strip _ _ _ (CoreReached.mapSig hf hin hout hc leafL hv) hn' hk' col z
    rw [CoreVisit.mapSig_armCR Wk hf hin, CoreVisit.mapSig_stripChild hf hin hout] at h
    rw [← CoreVisit.mapSig_entryNZ_eq hf hout v, h]
    simp only [CoreVisit.mapSig_entryNZ_eq hf hout]


include hf hin hout hc in
/-- **The word tables at the nodes of a core pass from the walk with the coupons mapped**, with the output classes,
the indices, the column map and the diagonal read at the mapped visits and nodes. -/
theorem CoreSegWordTables.of_mapSig {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    {oc : CoreVisit.Of (Wk.mapSig f) → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop}
    {rel : ℕ → (Fin N → Fin q) → Prop} {Lb : ℕ}
    {idIdx wtIdx : CExpr S' → ℕ → H → H → Fin M.blocks → Fin nC → ℕ} {repB : Fin nC → Fin M.blocks}
    {colMap : CoreVisit.Of (Wk.mapSig f) → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of (Wk.mapSig f) → (Fin N → Fin q) → Prop}
    (HW : CoreSegWordTables (Wk.mapSig f) (Ev.mapSig f) ok D localL stripL leafL nC carries' oc rel Lb idIdx wtIdx
      repB cls colMap dg (coreAtMapSig p₀)) :
    CoreSegWordTables Wk Ev ok D localL stripL leafL nC carries (fun w => oc (CoreVisit.mapSig f Wk w)) rel Lb
      (fun c => idIdx (CExpr.mapSig f c)) (fun c => wtIdx (CExpr.mapSig f c)) repB cls
      (fun w => colMap (CoreVisit.mapSig f Wk w)) (fun w => dg (CoreVisit.mapSig f Wk w)) p₀ where
  identLt c off ρ s col K hk := HW.identLt _ off ρ s col K (by rw [coreKind_mapSig]; exact hk)
  identO w tv st hR hk col K z :=
    HW.identO _ tv st (CoreReachedAt.mapSig Ev hf hin hout hc leafL nC hR)
      (by show coreKind _ _ _ (CExpr.mapSig f w.row.node) = _; rw [coreKind_mapSig]; exact hk) col K z
  stripLt c off ρ s col K hk := HW.stripLt _ off ρ s col K (by rw [coreKind_mapSig]; exact hk)
  hwt w tv st a b hR hn hk col K z hok := by
    have hn' : (CoreVisit.mapSig f Wk w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := HW.hwt _ tv st _ _ (CoreReachedAt.mapSig Ev hf hin hout hc leafL nC hR) hn' hk' col K z hok
    rw [CoreVisit.mapSig_armCR Wk hf hin, CoreVisit.mapSig_stripChild hf hin hout] at h
    exact h
  hwt0 w tv st a b hR hn hk col K z hrel := by
    have hn' : (CoreVisit.mapSig f Wk w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    exact HW.hwt0 _ tv st _ _ (CoreReachedAt.mapSig Ev hf hin hout hc leafL nC hR) hn' hk' col K z hrel
  hcov w tv st a b hR hn hk col z b' hz hok hcm := by
    have hn' : (CoreVisit.mapSig f Wk w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := HW.hcov _ tv st _ _ (CoreReachedAt.mapSig Ev hf hin hout hc leafL nC hR) hn' hk' col z b' hz hok hcm
    rw [CoreVisit.mapSig_armCR Wk hf hin, CoreVisit.mapSig_stripChild hf hin hout] at h
    exact h
  hrep w tv st a b hR hn hk b' K hcl := by
    have hn' : (CoreVisit.mapSig f Wk w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := HW.hrep _ tv st _ _ (CoreReachedAt.mapSig Ev hf hin hout hc leafL nC hR) hn' hk' b' K
    rw [CoreVisit.mapSig_armCR Wk hf hin, CoreVisit.mapSig_stripChild hf hin hout] at h
    exact h hcl

end NativeT

end SymPlGH.Evaluation.Odd.Record
