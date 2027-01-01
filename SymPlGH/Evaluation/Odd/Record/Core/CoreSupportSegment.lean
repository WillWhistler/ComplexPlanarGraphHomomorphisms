module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFamily

/-!
# The segment of the nested fold of an island core

Lemma 14.36 (the supports at the local composites, the tensor products and the word subdivisions, and the
direction fibres, at the nodes of the enlarged tree of Lemma 14.37), Section 12.

The definitions of the nodes of the enlarged tree of a core, in the order of `siteDefs` with the blocks `coreBlkL`,
`coreBlkC` and `coreBlkT`, denote the supports, directions and output classes of the visits (`NzF`, `DrF`, `OcF`) when
those satisfy the identities of their blocks (`CoreSegHyps`):

* at a leaf coupon and a decoder leaf, the unions of the fibres of its readings; at an outer identity, the word table of
  its output;
* at a local coupon followed by a node, the union over a fibre of its local reading and a direction of the
  node;
* at a word subdivision, the union over the classes of the image of the column under the right outer word
  of the support of the child at the representative, and the directions as fibres of a label on the support;
* at a tensor product of nodes, the union over a direction of the right arm and a direction of the left arm at
  the output left block of the first;
* the output classes as in Lemma 14.36: those of the second arm of a composite, and the union over
  the class at the cut at
  a tensor product.

The tensor products inside a word subdivision copy the supports and directions of its child (`denotesAt_coreSeg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef)
open EvenProg (rootAt)

section Segment

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r₀ : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) {nC : ℕ}
  (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop) (carries : Fin S.coupons → Bool)
  (lab : ℕ → (Fin N → Fin q) → Fin r₀)
  (lSup : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → List (List ℕ))
  (lDir : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin (coreDirN Ev.P) → List (List ℕ))
  (lOut : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin nC → List (List ℕ))
  (idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ)
  (locSup : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → List (ℕ × Fin (coreDirN Ev.P)))
  (locDir : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → Fin (coreDirN Ev.P) → List (ℕ × Fin (coreDirN Ev.P)))
  (wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ) (repB : Fin nC → Fin M.blocks)
  (sLab : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → ℕ) (dcode : Fin (coreDirN Ev.P) → Fin r₀)
  (tensPairs : CExpr S → ℕ → H → H → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
  (tensDir : CExpr S → ℕ → H → H → Fin (coreDirN Ev.P) → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
  (outLeftB : Fin (coreDirN Ev.P) → Fin M.blocks) (repO : Fin nC → Fin M.blocks)

/-! ## The visits with their tokens and the indices of their definitions -/

variable (nC) in
/-- The first arm of a composite with the first token of its subterm and the index of its first definition. -/
def CoreVisit.atCL (p : CoreVisit.Of Wk × ℕ × ℕ) (f g : CExpr S) : CoreVisit.Of Wk × ℕ × ℕ :=
  (CoreVisit.armCL Wk p.1 f g, p.2.1, p.2.2)

variable (nC) in
/-- The second arm of a composite, after the tokens and the definitions of the first. -/
def CoreVisit.atCR (p : CoreVisit.Of Wk × ℕ × ℕ) (f g : CExpr S) : CoreVisit.Of Wk × ℕ × ℕ :=
  (CoreVisit.armCR Wk p.1 f g, p.2.1 + f.tokens.length,
    p.2.2 + coreWidth M.blocks (coreDirN Ev.P) nC * evalVisits carries (isLeafC leafL) f)

variable (nC) in
/-- The left arm of a tensor product with the first token of its subterm and the index of its first definition. -/
def CoreVisit.atTL (p : CoreVisit.Of Wk × ℕ × ℕ) (f g : CExpr S) : CoreVisit.Of Wk × ℕ × ℕ :=
  (CoreVisit.armTL Wk p.1 f g, p.2.1, p.2.2)

variable (nC) in
/-- The right arm of a tensor product, after the tokens and the definitions of the left one. -/
def CoreVisit.atTR (p : CoreVisit.Of Wk × ℕ × ℕ) (f g : CExpr S) : CoreVisit.Of Wk × ℕ × ℕ :=
  (CoreVisit.armTR Wk p.1 f g, p.2.1 + f.tokens.length,
    p.2.2 + coreWidth M.blocks (coreDirN Ev.P) nC * evalVisits carries (isLeafC leafL) f)

variable (nC) in
/-- **The visits reached from a root with the first tokens of their subterms and the indices of their first
definitions** (the places of their definitions in `siteDefs`). -/
def CoreReachedAt (p₀ p : CoreVisit.Of Wk × ℕ × ℕ) : Prop :=
  WalkVisits carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
    (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) p₀ p

variable (nC) in
/-- The index of the block of the first arm of a composite `.comp f g` whose definitions start at `st`. -/
def coreArmBlock (st : ℕ) (f : CExpr S) : ℕ :=
  st + coreWidth M.blocks (coreDirN Ev.P) nC * evalVisits carries (isLeafC leafL) f -
    coreWidth M.blocks (coreDirN Ev.P) nC

/-- **The identities of the blocks of the nested fold** at the visits reached from the root, for a family of relations
`rel` agreeing with the definitions before the index `L` (where the fibres of the readings and the word tables are):
at the leaves, the unions of the fibres of their readings and the word tables of the outer identities; at the
composites and tensor products, the identities of the supports and of the output classes of
Lemma 14.36, from the relations of the blocks of their arms. -/
structure CoreSegHyps (L : ℕ) (rel : ℕ → (Fin N → Fin q) → Prop) (p₀ : CoreVisit.Of Wk × ℕ × ℕ) : Prop where
  leafLt : ∀ c t off ρ s, coreKind localL stripL leafL c = .leaf →
    (∀ col, ∀ js ∈ lSup c t off ρ s col, ∀ j ∈ js, j < L) ∧
      (∀ col r, ∀ js ∈ lDir c t off ρ s col r, ∀ j ∈ js, j < L) ∧
        ∀ col K, ∀ js ∈ lOut c t off ρ s col K, ∀ j ∈ js, j < L
  leafS : ∀ v t st, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) →
      coreKind localL stripL leafL v.row.node = .leaf → ∀ col z,
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ js ∈ lSup v.row.node (rootAt t v.row.node) v.row.off v.row.ρ v.s col, ∀ j ∈ js, rel j z) ∧
    (∀ r, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col r z ↔
      D z ∧ ∃ js ∈ lDir v.row.node (rootAt t v.row.node) v.row.off v.row.ρ v.s col r, ∀ j ∈ js, rel j z) ∧
    ∀ K, CoreVisit.OcF Wk localL stripL leafL oc v col K z ↔
      D z ∧ ∃ js ∈ lOut v.row.node (rootAt t v.row.node) v.row.off v.row.ρ v.s col K, ∀ j ∈ js, rel j z
  identLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K < L
  identO : ∀ v t st, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) →
      coreKind localL stripL leafL v.row.node = .ident → ∀ col K z,
    CoreVisit.OcF Wk localL stripL leafL oc v col K z ↔
      D z ∧ rel (idIdx v.row.node v.row.off v.row.ρ v.s col K) z
  localLt : ∀ c off ρ s bf col, coreKind localL stripL leafL c = .local →
    (∀ x ∈ locSup c off ρ s bf col, x.1 < L) ∧ ∀ r, ∀ x ∈ locDir c off ρ s bf col r, x.1 < L
  localS : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) → v.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .local → ∀ col z,
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ x ∈ locSup (.comp f g) v.row.off v.row.ρ v.s
        (coreArmBlock Wk Ev leafL nC carries st f) col, rel x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) col x.2 z) ∧
    (∀ r, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col r z ↔
      D z ∧ ∃ x ∈ locDir (.comp f g) v.row.off v.row.ρ v.s
        (coreArmBlock Wk Ev leafL nC carries st f) col r, rel x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) col x.2 z) ∧
    ∀ K, CoreVisit.OcF Wk localL stripL leafL oc v col K z ↔
      D z ∧ CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v f g) col K z
  stripLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .strip → wtIdx c off ρ s col K < L
  stripS : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) → v.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ K, rel (wtIdx (.comp f g) v.row.off v.row.ρ v.s col K) z ∧
        CoreVisit.NzF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) (repB K) z) ∧
    (∀ r, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col r z ↔
      CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ∧
        lab (sLab (.comp f g) v.row.off v.row.ρ v.s (coreArmBlock Wk Ev leafL nC carries st f) col) z = dcode r) ∧
    ∀ K, CoreVisit.OcF Wk localL stripL leafL oc v col K z ↔
      D z ∧ CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v f g) col K z
  tensS : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) → v.row.node = .tensor f g →
      coreKind localL stripL leafL (.tensor f g) = .tensor → ∀ col z,
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ x ∈ tensPairs (.tensor f g) v.row.off v.row.ρ v.s,
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g) col x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g) (outLeftB x.1)
          x.2 z) ∧
    ∀ r, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col r z ↔
      D z ∧ ∃ x ∈ tensDir (.tensor f g) v.row.off v.row.ρ v.s r,
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g) col x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g) (outLeftB x.1)
          x.2 z
  tensO : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) → v.row.node = .tensor f g → ∀ col K z,
    CoreVisit.OcF Wk localL stripL leafL oc v col K z ↔
      D z ∧ ∃ K', CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armTR Wk v f g) col K' z ∧
        CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armTL Wk v f g) (repO K') K z
  innerChild : ∀ v t st C w, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) →
      v.row.node = .tensor C (.identity w) → coreKind localL stripL leafL (.tensor C (.identity w)) = .inner →
    coreKind localL stripL leafL C = .leaf ∨ coreKind localL stripL leafL C = .local ∨
      coreKind localL stripL leafL C = .strip ∨ coreKind localL stripL leafL C = .tensor

/-! ## The relations of the kinds -/

omit [Group H] in
/-- An evaluation leaf has kind `leaf`, `ident`, `none` or one of the other entry kinds. -/
theorem coreKind_of_isEvalLeaf {c : CExpr S} (hc : IsEvalLeaf carries (isLeafC leafL) c) :
    coreKind localL stripL leafL c = .leaf ∨ coreKind localL stripL leafL c = .ident ∨
      coreKind localL stripL leafL c = .none := by
  cases c with
  | comp f g =>
      cases f with
      | table l s t =>
          exfalso
          simp only [IsEvalLeaf, isLeafC, occReadNode, Bool.or_false] at hc
          exact Bool.false_ne_true hc
      | _ =>
          simp only [coreKind]
          split_ifs <;> simp
  | tensor f g => exact hc.elim
  | table l s t =>
      simp only [coreKind]
      split_ifs <;> simp
  | identity _ => simp [coreKind]
  | _ => simp [coreKind]

omit [Group H] in
/-- The kind of a composite inside an island. -/
theorem coreKind_comp_of_island {f g : CExpr S} (hni : (isLeafC leafL (.comp f g) || occReadNode carries f g) = false) :
    coreKind localL stripL leafL (.comp f g) = .local ∨ coreKind localL stripL leafL (.comp f g) = .strip ∨
      coreKind localL stripL leafL (.comp f g) = .none := by
  have h : isLeafC leafL (.comp f g) = false := by
    simp only [Bool.or_eq_false_iff] at hni
    exact hni.1
  cases f with
  | table l s t =>
      simp only [coreKind]
      split_ifs <;> simp
  | _ => simp [coreKind, h]

omit [Group H] in
/-- A tensor product has kind `tensor`, `outer` or `inner`. -/
theorem coreKind_tensor (f g : CExpr S) :
    coreKind localL stripL leafL (.tensor f g) = .tensor ∨ coreKind localL stripL leafL (.tensor f g) = .outer ∨
      coreKind localL stripL leafL (.tensor f g) = .inner := by
  unfold coreKind
  split <;> simp_all

/-- The nonzero flag of an entry-kind visit. -/
theorem nzF_of_kind_entry (v : CoreVisit.Of Wk)
    (h : coreKind localL stripL leafL v.row.node = .leaf ∨ coreKind localL stripL leafL v.row.node = .local ∨
      coreKind localL stripL leafL v.row.node = .strip ∨ coreKind localL stripL leafL v.row.node = .tensor) :
    CoreVisit.NzF Wk Ev ok D localL stripL leafL v = CoreVisit.entryNZ Wk Ev ok D v ∧
      CoreVisit.DrF Wk Ev ok D localL stripL leafL v = CoreVisit.entryDir Wk Ev ok D v := by
  unfold CoreVisit.NzF CoreVisit.DrF
  rcases h with h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩

/-- The nonzero flag of a child-kind visit. -/
theorem nzF_of_kind_child (v : CoreVisit.Of Wk)
    (h : coreKind localL stripL leafL v.row.node = .outer ∨ coreKind localL stripL leafL v.row.node = .inner) :
    CoreVisit.NzF Wk Ev ok D localL stripL leafL v =
        CoreVisit.entryNZ Wk Ev ok D (CoreVisit.stripChild Wk v) ∧
      CoreVisit.DrF Wk Ev ok D localL stripL leafL v =
        CoreVisit.entryDir Wk Ev ok D (CoreVisit.stripChild Wk v) := by
  unfold CoreVisit.NzF CoreVisit.DrF
  rcases h with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩

/-- The nonzero flag of an empty-kind visit. -/
theorem nzF_of_kind_empty (v : CoreVisit.Of Wk)
    (h : coreKind localL stripL leafL v.row.node = .ident ∨ coreKind localL stripL leafL v.row.node = .none) :
    (∀ col z, ¬ CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z) ∧
      ∀ col r z, ¬ CoreVisit.DrF Wk Ev ok D localL stripL leafL v col r z := by
  unfold CoreVisit.NzF CoreVisit.DrF
  rcases h with h | h <;> rw [h] <;> exact ⟨fun _ _ h => h, fun _ _ _ h => h⟩

omit [Group H] in
/-- A visit of kind `none` has no occurrence flag. -/
theorem ocF_of_kind_none (v : CoreVisit.Of Wk) (h : coreKind localL stripL leafL v.row.node = .none) :
    ∀ col K z, ¬ CoreVisit.OcF Wk localL stripL leafL oc v col K z := by
  unfold CoreVisit.OcF
  rw [h]
  exact fun _ _ _ h => h

/-! ## The blocks denote their relations -/

omit [Group H] in
/-- An existential over the empty list is false. -/
theorem coreExists_mem_nil_iff {α : Type} (P : α → Prop) (Q : Prop) : (Q ∧ ∃ x ∈ ([] : List α), P x) ↔ False := by
  simp

omit [Group H] in
/-- An existential over the singleton `[[j]]` is the relation at `j`. -/
theorem coreExists_mem_singleton_iff (j : ℕ) (rel : ℕ → (Fin N → Fin q) → Prop) (z : Fin N → Fin q) :
    (∃ js ∈ [[j]], ∀ i ∈ js, rel i z) ↔ rel j z := by
  simp

variable {L : ℕ} {rel : ℕ → (Fin N → Fin q) → Prop} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}

/-- **The blocks of the leaves of the walk denote their relations**, at their root tokens. -/
theorem denotesAt_coreBlkL
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L rel p₀)
    (v : CoreVisit.Of Wk) (tv st : ℕ)
    (hv : CoreReachedAt Wk Ev leafL nC carries p₀ (v, tv, st))
    (hl : IsEvalLeaf carries (isLeafC leafL) v.row.node) (t B : ℕ) (ht : t = rootAt tv v.row.node) (hL : L ≤ B)
    (hB : Block3Rel M.blocks (coreDirN Ev.P) nC rel B (CoreVisit.NzF Wk Ev ok D localL stripL leafL v)
      (CoreVisit.DrF Wk Ev ok D localL stripL leafL v) (CoreVisit.OcF Wk localL stripL leafL oc v)) :
    DenotesAt D lab B (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx
      v.row.node t v.row.off v.row.ρ v.s) rel := by
  subst ht
  rcases coreKind_of_isEvalLeaf localL stripL leafL carries hl with hk | hk | hk
  · simp only [coreBlkL, hk]
    obtain ⟨l1, l2, l3⟩ := Hs.leafLt _ _ _ _ _ hk
    exact denotesAt_unionsBlock hB ⟨fun col js hjs j hj => lt_of_lt_of_le (l1 col js hjs j hj) hL,
      fun col r js hjs j hj => lt_of_lt_of_le (l2 col r js hjs j hj) hL,
      fun col K js hjs j hj => lt_of_lt_of_le (l3 col K js hjs j hj) hL⟩
      (fun col z => (Hs.leafS v tv st hv hk col z).1) (fun col r z => (Hs.leafS v tv st hv hk col z).2.1 r)
      (fun col K z => (Hs.leafS v tv st hv hk col z).2.2 K)
  · simp only [coreBlkL, hk]
    have he := nzF_of_kind_empty Wk Ev ok D localL stripL leafL v (Or.inl hk)
    refine denotesAt_unionsBlock hB ⟨fun _ js hjs => absurd hjs List.not_mem_nil,
      fun _ _ js hjs => absurd hjs List.not_mem_nil, fun col K js hjs j hj => ?_⟩
      (fun col z => ⟨fun h => absurd h (he.1 col z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)
      (fun col r z => ⟨fun h => absurd h (he.2 col r z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)
      (fun col K z => by rw [coreExists_mem_singleton_iff]; exact Hs.identO v tv st hv hk col K z)
    simp only [List.mem_singleton] at hjs
    subst hjs
    simp only [List.mem_singleton] at hj
    rw [hj]
    exact lt_of_lt_of_le (Hs.identLt _ _ _ _ col K hk) hL
  · simp only [coreBlkL, hk]
    unfold emptyBlock
    have he := nzF_of_kind_empty Wk Ev ok D localL stripL leafL v (Or.inr hk)
    have ho := ocF_of_kind_none Wk localL stripL leafL oc v hk
    exact denotesAt_unionsBlock hB ⟨fun _ js hjs => absurd hjs List.not_mem_nil,
      fun _ _ js hjs => absurd hjs List.not_mem_nil, fun _ _ js hjs => absurd hjs List.not_mem_nil⟩
      (fun col z => ⟨fun h => absurd h (he.1 col z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)
      (fun col r z => ⟨fun h => absurd h (he.2 col r z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)
      (fun col K z => ⟨fun h => absurd h (ho col K z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)

omit [Group H] in
/-- An existential over `l.map f` is an existential over `l` through `f`. -/
theorem coreExists_mem_map_iff {α β : Type} (l : List α) (f : α → β) (P : β → Prop) :
    (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h⟩

omit [Group H] in
/-- A universal over `[a, b]` is the conjunction at `a` and `b`. -/
theorem coreForall_mem_pair_iff (a b : ℕ) (rel : ℕ → (Fin N → Fin q) → Prop) (z : Fin N → Fin q) :
    (∀ j ∈ [a, b], rel j z) ↔ rel a z ∧ rel b z := by
  simp

/-- **The blocks of the composites denote their relations.** -/
theorem denotesAt_coreBlkC
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L rel p₀)
    (v : CoreVisit.Of Wk) (tv st : ℕ) (f g : CExpr S)
    (hv : CoreReachedAt Wk Ev leafL nC carries p₀ (v, tv, st))
    (hc : v.row.node = .comp f g) (hni : (isLeafC leafL (.comp f g) || occReadNode carries f g) = false)
    (bf bg : ℕ) (hbf : bf = coreArmBlock Wk Ev leafL nC carries st f) (hL : L ≤ bf)
    (hfg : bf + coreWidth M.blocks (coreDirN Ev.P) nC ≤ bg)
    (hG : Block3Rel M.blocks (coreDirN Ev.P) nC rel bg
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g))
      (CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g))
      (CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v f g)))
    (hB : Block3Rel M.blocks (coreDirN Ev.P) nC rel (bg + coreWidth M.blocks (coreDirN Ev.P) nC)
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL v) (CoreVisit.DrF Wk Ev ok D localL stripL leafL v)
      (CoreVisit.OcF Wk localL stripL leafL oc v)) :
    DenotesAt D lab (bg + coreWidth M.blocks (coreDirN Ev.P) nC)
      (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode (.comp f g)
        v.row.off v.row.ρ v.s bf bg) rel := by
  have hW := (coreWidth M.blocks (coreDirN Ev.P) nC).zero_le
  subst hbf
  rcases coreKind_comp_of_island localL stripL leafL carries hni with hk | hk | hk
  · simp only [coreBlkC, hk]
    have hk' : coreKind localL stripL leafL v.row.node = .local := by rw [hc]; exact hk
    refine denotesAt_unionsBlock hB ⟨fun col js hjs j hj => ?_, fun col r js hjs j hj => ?_,
      fun col K js hjs j hj => ?_⟩ (fun col z => ?_) (fun col r z => ?_) (fun col K z => ?_)
    · simp only [List.mem_map] at hjs
      obtain ⟨x, hx, rfl⟩ := hjs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have h1 := (Hs.localLt (.comp f g) v.row.off v.row.ρ v.s _ col hk).1 x hx
      have h2 := mk_lt M.blocks (coreDirN Ev.P) col x.2
      unfold coreWidth at hfg ⊢
      rcases hj with rfl | rfl <;> omega
    · simp only [List.mem_map] at hjs
      obtain ⟨x, hx, rfl⟩ := hjs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have h1 := (Hs.localLt (.comp f g) v.row.off v.row.ρ v.s _ col hk).2 r x hx
      have h2 := mk_lt M.blocks (coreDirN Ev.P) col x.2
      unfold coreWidth at hfg ⊢
      rcases hj with rfl | rfl <;> omega
    · simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_singleton] at hj
      have h2 := mk_lt M.blocks nC col K
      unfold coreWidth
      omega
    · rw [(Hs.localS v tv st f g hv hc hk col z).1]
      simp only [coreExists_mem_map_iff, coreForall_mem_pair_iff, hG.2.1]
    · rw [(Hs.localS v tv st f g hv hc hk col z).2.1 r]
      simp only [coreExists_mem_map_iff, coreForall_mem_pair_iff, hG.2.1]
    · rw [(Hs.localS v tv st f g hv hc hk col z).2.2 K, coreExists_mem_singleton_iff, hG.2.2]
  · simp only [coreBlkC, hk]
    refine denotesAt_fibresBlock hB ⟨fun col js hjs j hj => ?_, fun col K js hjs j hj => ?_⟩ (fun col z => ?_)
      (fun col r z => (Hs.stripS v tv st f g hv hc hk col z).2.1 r) (fun col K z => ?_)
    · simp only [List.mem_map, List.mem_finRange, true_and] at hjs
      obtain ⟨K, rfl⟩ := hjs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have h1 := Hs.stripLt (.comp f g) v.row.off v.row.ρ v.s col K hk
      have h2 := (repB K).isLt
      unfold coreWidth at hfg ⊢
      rcases hj with rfl | rfl <;> omega
    · simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_singleton] at hj
      have h2 := mk_lt M.blocks nC col K
      unfold coreWidth
      omega
    · rw [(Hs.stripS v tv st f g hv hc hk col z).1]
      simp only [coreExists_mem_map_iff, List.mem_finRange, true_and, coreForall_mem_pair_iff, hG.1]
    · rw [(Hs.stripS v tv st f g hv hc hk col z).2.2 K, coreExists_mem_singleton_iff, hG.2.2]
  · simp only [coreBlkC, hk]
    unfold emptyBlock
    have hk' : coreKind localL stripL leafL v.row.node = .none := by rw [hc]; exact hk
    have he := nzF_of_kind_empty Wk Ev ok D localL stripL leafL v (Or.inr hk')
    have ho := ocF_of_kind_none Wk localL stripL leafL oc v hk'
    exact denotesAt_unionsBlock hB ⟨fun _ js hjs => absurd hjs List.not_mem_nil,
      fun _ _ js hjs => absurd hjs List.not_mem_nil, fun _ _ js hjs => absurd hjs List.not_mem_nil⟩
      (fun col z => ⟨fun h => absurd h (he.1 col z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)
      (fun col r z => ⟨fun h => absurd h (he.2 col r z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)
      (fun col K z => ⟨fun h => absurd h (ho col K z), fun h => ((coreExists_mem_nil_iff _ _).mp h).elim⟩)

omit [Group H] in
/-- A tensor product with an identity on the right has kind `inner`. -/
theorem coreKind_tensor_identity (C : CExpr S) (w : ℕ × Bool) :
    coreKind localL stripL leafL (.tensor C (.identity w)) = .inner := by
  cases C <;> rfl

omit [Group H] in
/-- An outer tensor product is an identity tensored with a tensor product ending in an identity. -/
theorem coreKind_outer_shape {f g : CExpr S} (h : coreKind localL stripL leafL (.tensor f g) = .outer) :
    ∃ w₁ C w₂, f = .identity w₁ ∧ g = .tensor C (.identity w₂) := by
  cases f with
  | identity w₁ =>
      cases g with
      | tensor C g' =>
          cases g' with
          | identity w₂ => exact ⟨w₁, C, w₂, rfl, rfl⟩
          | _ => simp [coreKind] at h
      | _ => simp [coreKind] at h
  | _ => cases g <;> simp [coreKind] at h

omit [Group H] in
/-- An inner tensor product has an identity as its right factor. -/
theorem coreKind_inner_shape {f g : CExpr S} (h : coreKind localL stripL leafL (.tensor f g) = .inner) :
    ∃ w₂, g = .identity w₂ := by
  cases g with
  | identity w₂ => exact ⟨w₂, rfl⟩
  | tensor g₁ g₂ =>
      cases f with
      | identity w₁ =>
          cases g₂ with
          | identity w₂ => simp [coreKind] at h
          | _ => simp [coreKind] at h
      | _ => simp [coreKind] at h
  | _ => cases f <;> simp [coreKind] at h

/-- **The blocks of the tensor products denote their relations.** -/
theorem denotesAt_coreBlkT
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L rel p₀)
    (v : CoreVisit.Of Wk) (tv st : ℕ) (f g : CExpr S)
    (hv : CoreReachedAt Wk Ev leafL nC carries p₀ (v, tv, st))
    (hc : v.row.node = .tensor f g) (bf bg : ℕ) (hfg : bf + coreWidth M.blocks (coreDirN Ev.P) nC ≤ bg)
    (hF : Block3Rel M.blocks (coreDirN Ev.P) nC rel bf
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g))
      (CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g))
      (CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armTL Wk v f g)))
    (hG : Block3Rel M.blocks (coreDirN Ev.P) nC rel bg
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g))
      (CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g))
      (CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armTR Wk v f g)))
    (hB : Block3Rel M.blocks (coreDirN Ev.P) nC rel (bg + coreWidth M.blocks (coreDirN Ev.P) nC)
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL v) (CoreVisit.DrF Wk Ev ok D localL stripL leafL v)
      (CoreVisit.OcF Wk localL stripL leafL oc v)) :
    DenotesAt D lab (bg + coreWidth M.blocks (coreDirN Ev.P) nC)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO (.tensor f g)
        v.row.off v.row.ρ v.s bf bg) rel := by
  -- the output part, common to the three kinds
  have hOut : ∀ col K, ∀ js ∈ tensorOut M.blocks (coreDirN Ev.P) nC repO bf bg col K, ∀ j ∈ js,
      j < bg + coreWidth M.blocks (coreDirN Ev.P) nC := by
    intro col K js hjs j hj
    simp only [tensorOut, List.mem_map, List.mem_finRange, true_and] at hjs
    obtain ⟨K', rfl⟩ := hjs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have h1 := mk_lt M.blocks nC col K'
    have h2 := mk_lt M.blocks nC (repO K') K
    unfold coreWidth at hfg ⊢
    rcases hj with rfl | rfl <;> omega
  have hO : ∀ col K z, CoreVisit.OcF Wk localL stripL leafL oc v col K z ↔
      D z ∧ ∃ js ∈ tensorOut M.blocks (coreDirN Ev.P) nC repO bf bg col K, ∀ j ∈ js, rel j z := by
    intro col K z
    rw [Hs.tensO v tv st f g hv hc col K z]
    simp only [tensorOut, coreExists_mem_map_iff, List.mem_finRange, true_and, coreForall_mem_pair_iff, hG.2.2, hF.2.2]
  rcases coreKind_tensor localL stripL leafL f g with hk | hk | hk
  · simp only [coreBlkT, hk]
    refine denotesAt_unionsBlock hB ⟨fun col js hjs j hj => ?_, fun col r js hjs j hj => ?_, hOut⟩
      (fun col z => ?_) (fun col r z => ?_) hO
    · simp only [List.mem_map] at hjs
      obtain ⟨x, -, rfl⟩ := hjs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have h1 := mk_lt M.blocks (coreDirN Ev.P) col x.1
      have h2 := mk_lt M.blocks (coreDirN Ev.P) (outLeftB x.1) x.2
      unfold coreWidth at hfg ⊢
      rcases hj with rfl | rfl <;> omega
    · simp only [List.mem_map] at hjs
      obtain ⟨x, -, rfl⟩ := hjs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have h1 := mk_lt M.blocks (coreDirN Ev.P) col x.1
      have h2 := mk_lt M.blocks (coreDirN Ev.P) (outLeftB x.1) x.2
      unfold coreWidth at hfg ⊢
      rcases hj with rfl | rfl <;> omega
    · rw [(Hs.tensS v tv st f g hv hc hk col z).1]
      simp only [coreExists_mem_map_iff, coreForall_mem_pair_iff, hG.2.1, hF.2.1]
    · rw [(Hs.tensS v tv st f g hv hc hk col z).2 r]
      simp only [coreExists_mem_map_iff, coreForall_mem_pair_iff, hG.2.1, hF.2.1]
  · obtain ⟨w₁, C, w₂, rfl, rfl⟩ := coreKind_outer_shape localL stripL leafL hk
    simp only [coreBlkT, hk]
    have hkv : coreKind localL stripL leafL v.row.node = .outer := by rw [hc]; exact hk
    have hkg : coreKind localL stripL leafL
        (CoreVisit.armTR Wk v (.identity w₁) (.tensor C (.identity w₂))).row.node = .inner :=
      coreKind_tensor_identity localL stripL leafL C w₂
    have e1 := nzF_of_kind_child Wk Ev ok D localL stripL leafL v (Or.inl hkv)
    have e2 := nzF_of_kind_child Wk Ev ok D localL stripL leafL _ (Or.inr hkg)
    have hch : CoreVisit.stripChild Wk v = CoreVisit.stripChild Wk
        (CoreVisit.armTR Wk v (.identity w₁) (.tensor C (.identity w₂))) := by
      have hn : (CoreVisit.armTR Wk v (.identity w₁) (.tensor C (.identity w₂))).row.node =
          .tensor C (.identity w₂) := rfl
      unfold CoreVisit.stripChild
      rw [hc, hn]
      cases C <;> rfl
    refine denotesAt_unionsBlock hB ⟨fun col js hjs j hj => ?_, fun col r js hjs j hj => ?_, hOut⟩
      (fun col z => ?_) (fun col r z => ?_) hO
    · simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_singleton] at hj
      unfold coreWidth at hfg ⊢
      rw [hj]
      omega
    · simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_singleton] at hj
      have h1 := mk_lt M.blocks (coreDirN Ev.P) col r
      unfold coreWidth at hfg ⊢
      rw [hj]
      omega
    · rw [coreExists_mem_singleton_iff, hG.1, e1.1, e2.1, hch]
      exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩
    · rw [coreExists_mem_singleton_iff, hG.2.1, e1.2, e2.2, hch]
      exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩
  · obtain ⟨w₂, rfl⟩ := coreKind_inner_shape localL stripL leafL hk
    simp only [coreBlkT, hk]
    have hkv : coreKind localL stripL leafL v.row.node = .inner := by rw [hc]; exact hk
    have e1 := nzF_of_kind_child Wk Ev ok D localL stripL leafL v (Or.inr hkv)
    have e2 := nzF_of_kind_entry Wk Ev ok D localL stripL leafL
      (CoreVisit.armTL Wk v f (.identity w₂)) (Hs.innerChild v tv st f w₂ hv hc hk)
    have hch : CoreVisit.stripChild Wk v = CoreVisit.armTL Wk v f (.identity w₂) := by
      unfold CoreVisit.stripChild
      rw [hc]
      cases f <;> rfl
    refine denotesAt_unionsBlock hB ⟨fun col js hjs j hj => ?_, fun col r js hjs j hj => ?_, hOut⟩
      (fun col z => ?_) (fun col r z => ?_) hO
    · simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_singleton] at hj
      unfold coreWidth at hfg ⊢
      rw [hj]
      omega
    · simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_singleton] at hj
      have h1 := mk_lt M.blocks (coreDirN Ev.P) col r
      unfold coreWidth at hfg ⊢
      rw [hj]
      omega
    · rw [coreExists_mem_singleton_iff, hF.1, e1.1, e2.1, hch]
      exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩
    · rw [coreExists_mem_singleton_iff, hF.2.1, e1.2, e2.2, hch]
      exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩

/-- **The definitions of the nested fold of a core denote the relations of its visits** (Section 12,
Lemmas 14.36 and 14.37): the definitions of `siteDefs` over the enlarged tree from the root visit
`v₀`, its tokens starting at
any `q`, with the blocks `coreBlkL`, `coreBlkC` and `coreBlkT`, placed after the index `L` where the relations of the
visits are, denote them, under the identities of the blocks (`CoreSegHyps`). -/
theorem denotesAt_coreSeg
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L rel p₀)
    (hL : L ≤ p₀.2.2)
    (hrels : RelsAt rel p₀.2.2 (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) p₀.1.row.node p₀.1)) :
    DenotesAt D lab p₀.2.2 (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
      (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) p₀.1.row.node p₀.2.1
      p₀.1.row.off p₀.1.row.ρ p₀.1.s p₀.2.2) rel := by
  have hrels' := hrels
  rw [← walkRels_map carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
    (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
    (CoreVisit.OcF Wk localL stripL leafL oc) Prod.fst (armCL' := CoreVisit.atCL Wk)
    (armCR' := CoreVisit.atCR Wk Ev leafL nC carries) (armTL' := CoreVisit.atTL Wk)
    (armTR' := CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) p₀.1.row.node p₀] at hrels'
  exact denotesAt_walk Wk.inProgram Wk.outP carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (fun p => p.1.row.off) (fun p => p.1.row.ρ) (fun p => p.1.s) (CoreVisit.atCL Wk)
    (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
    (CoreVisit.atTR Wk Ev leafL nC carries) M.blocks (coreDirN Ev.P) nC
    (fun p => CoreVisit.NzF Wk Ev ok D localL stripL leafL p.1)
    (fun p => CoreVisit.DrF Wk Ev ok D localL stripL leafL p.1)
    (fun p => CoreVisit.OcF Wk localL stripL leafL oc p.1)
    (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
    (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
    (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) p₀ L
    (fun p => p.2.1) (fun p => p.2.2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
    (length_coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
    (length_coreBlkT localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
    (length_coreBlkL localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx)
    (fun p hp hl t B ht hB hb => denotesAt_coreBlkL Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut
      idIdx locSup locDir wtIdx repB sLab dcode tensPairs tensDir outLeftB repO Hs p.1 p.2.1 p.2.2 hp hl t B ht hB hb)
    (fun p f g hp hc hni bf bg hbf hbL hfg _ hG hB => denotesAt_coreBlkC Wk Ev ok D localL stripL leafL oc
      carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab dcode tensPairs tensDir outLeftB repO Hs p.1 p.2.1
      p.2.2 f g hp hc hni bf bg hbf hbL hfg hG hB)
    (fun p f g hp hc bf bg _ hfg hF hG hB => denotesAt_coreBlkT Wk Ev ok D localL stripL leafL oc carries lab
      lSup lDir lOut idIdx locSup locDir wtIdx repB sLab dcode tensPairs tensDir outLeftB repO Hs p.1 p.2.1 p.2.2 f g
      hp hc bf bg hfg hF hG hB)
    p₀.1.row.node p₀ WalkVisits.root rfl p₀.2.1 p₀.2.2 rfl rfl hL hrels'

end Segment

end SymPlGH.Evaluation.Odd.Record
