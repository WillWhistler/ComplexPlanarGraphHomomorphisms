module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportEntries
public import SymPlGH.Evaluation.Summation.ClassUnion

/-!
# The unions of the nested fold are preserved and its fibres are fibres of label congruences

Lemma 14.36 (the set of the tuples at which the row or the scalar of a node at a column is
nonzero is preserved by the operation, and so are, at a bounded port, the direction fibres, which are the fibres
of the label sending `z` to the representative of `x_(v,γ)(z)`, with the congruence `E` of Section 14),
Section 14 at the enlarged ports of Lemma 14.37, Section 12.

The facts of the pair test at the enlarged ports (`CoreNative`): at every visit of the enlarged tree reached from the
root whose node is read by the evaluator at its own entry (`CoreEntryKind`: a leaf, a local composite, a word
subdivision or a tensor product other than those around the child of a subdivision, whose children have such nodes)
and every column, the support of the entry is preserved, the label of its representative, the top label of the
node at its lift and the label of the evaluator (`dirLabel`: the parallel rows of one summand of Lemma 12.7) is a
congruence of the support, the support is constant on the visible classes, and at a word subdivision it is, on the
diagonal of the readings of the far and the dual letters (Lemma 14.37: the cup of a letter is nonzero only on the pairs
of its bijection), the support of the child at the image of the column under the right outer word. From them:

* `nzF_drF_closed`: the supports and the directions of the reached visits are preserved, the directions as
  fibres of a label congruence (`preserves_fibre`);
* `segment_closed`: every relation of the definitions of the nested fold is preserved;
* `segment_fibresCong`: every fibre of the nested fold (the directions at the word subdivisions) is the fibre of a label
  congruence, when the label of the fibre reads the label of the directions through an injective code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef)
open SymPlGH.Core (LabelCongruence)

section Native

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r₀ : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) (carries : Fin S.coupons → Bool)

/-- **The label of the direction fibres of a visit at a column** (Lemma 14.36, the parallel rows of one summand of
Lemma 12.7): the code of the representative of its entry, the top label of the node at its lift and the label of the
evaluator, `Fin.last` off the support. -/
def dirLabel (v : CoreVisit.Of Wk) (col : Fin M.blocks) (z : Fin N → Fin q) : Fin (coreDirN Ev.P + 1) :=
  match CoreVisit.entryOf Wk Ev v z col with
  | some (some (_, r)) => (coreDirCode Ev.P (r, CoreVisit.topOf Wk v z, v.tw z)).castSucc
  | _ => Fin.last _

/-- **A direction fibre is the fibre of the label of the representative, the top label and the label on the
support.** -/
theorem entryDir_iff (v : CoreVisit.Of Wk) (col : Fin M.blocks) (i : Fin (coreDirN Ev.P)) (z : Fin N → Fin q) :
    CoreVisit.entryDir Wk Ev ok D v col i z ↔
      CoreVisit.entryNZ Wk Ev ok D v col z ∧ dirLabel Wk Ev v col z = i.castSucc := by
  constructor
  · rintro ⟨hok, hz, ⟨g, hg⟩, htp, htw⟩
    refine ⟨⟨hok, hz, g, _, hg⟩, ?_⟩
    unfold dirLabel
    rw [hg]
    simp only
    rw [htp, htw]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨⟨hok, hz, g, r', hg⟩, hl⟩
    unfold dirLabel at hl
    rw [hg] at hl
    simp only [Fin.castSucc_inj] at hl
    subst hl
    exact CoreVisit.entryDir_of_entry Wk Ev ok D v col z hok hz hg

variable (op : Fin q → Fin q → Fin q → Fin q) {nC : ℕ} (cls : H → Fin M.blocks → Option (Fin nC))
  (colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks))
  (dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop)

/-- The visits of the enlarged tree reached from the root visit. -/
abbrev CoreReached (u₀ v : CoreVisit.Of Wk) : Prop :=
  WalkVisits carries (isLeafC leafL) (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
    (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) u₀ v

/-- **The nodes read by the evaluator at their own entries** (Lemma 14.36): the leaves, the local composites, the word
subdivisions and the tensor products other than those around the child of a subdivision. The outer identities and the
first arms of the composites have no block of their own (`nzF_of_kind_empty`), and the tensor products around the
child of a subdivision are read at the child (`nzF_of_kind_child`). -/
def CoreEntryKind (c : CExpr S) : Prop :=
  coreKind localL stripL leafL c = .leaf ∨ coreKind localL stripL leafL c = .local ∨
    coreKind localL stripL leafL c = .strip ∨ coreKind localL stripL leafL c = .tensor

/-- The reached visits whose nodes are read by the evaluator at their own entries. -/
abbrev CoreReachedE (u₀ v : CoreVisit.Of Wk) : Prop :=
  CoreReached Wk leafL carries u₀ v ∧ CoreEntryKind localL stripL leafL v.row.node

/-- **The facts of the pair test at the enlarged ports** (Lemma 12.7 at the enlarged ports of
Lemmas 14.36 and 14.37), at
every visit of the enlarged tree reached from the root visit `u₀` of a core and every column: the support
is preserved, the label of the directions is a congruence of the support, the support is constant on the visible
classes of the column (`cls` the classes at the lift of the visit), and at a word subdivision the support is, on the
diagonal `dg` of the tuples (the readings of the far and the dual letter of every letter of its word agree), that of
the child at the image of the column under the right outer word (`colMap`), and empty off the diagonal. -/
structure CoreNative (u₀ : CoreVisit.Of Wk) : Prop where
  closed : ∀ v, CoreReachedE Wk localL stripL leafL carries u₀ v → ∀ col,
    PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D v col)
  congruent : ∀ v, CoreReachedE Wk localL stripL leafL carries u₀ v → ∀ col,
    LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D v col) (dirLabel Wk Ev v col)
  classConst : ∀ v, CoreReachedE Wk localL stripL leafL carries u₀ v → ∀ b b', cls v.row.ρ b = cls v.row.ρ b' →
    (cls v.row.ρ b).isSome → CoreVisit.entryNZ Wk Ev ok D v b = CoreVisit.entryNZ Wk Ev ok D v b'
  childKind : ∀ v, CoreReached Wk leafL carries u₀ v →
    (coreKind localL stripL leafL v.row.node = .outer ∨ coreKind localL stripL leafL v.row.node = .inner) →
      CoreEntryKind localL stripL leafL (CoreVisit.stripChild Wk v).row.node
  strip : ∀ v f g, CoreReached Wk leafL carries u₀ v → v.row.node = .comp f g →
    coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
      CoreVisit.entryNZ Wk Ev ok D v col z ↔ D z ∧ dg v z ∧ ∃ b, colMap v z col = some b ∧
        CoreVisit.entryNZ Wk Ev ok D (CoreVisit.stripChild Wk (CoreVisit.armCR Wk v f g)) b z

variable {Wk Ev ok D localL stripL leafL carries op cls colMap dg}

/-- The child of a tensor product inside a word subdivision is reached. -/
theorem CoreReached.stripChild {u₀ v : CoreVisit.Of Wk} (hv : CoreReached Wk leafL carries u₀ v) :
    CoreReached Wk leafL carries u₀ (CoreVisit.stripChild Wk v) := by
  unfold CoreVisit.stripChild
  split
  · exact WalkVisits.tensorL (WalkVisits.tensorR hv (by assumption)) rfl
  · exact WalkVisits.tensorL hv (by assumption)
  · exact hv

/-- **The supports and directions of the reached visits are preserved** (Lemma 14.36; the directions as fibres of the
congruence of their label, Section 12). -/
theorem nzF_drF_closed (hmal : IsMalTsev op) {u₀ : CoreVisit.Of Wk}
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀) (v : CoreVisit.Of Wk)
    (hv : CoreReached Wk leafL carries u₀ v) :
    (∀ col, PreservesRelation op (CoreVisit.NzF Wk Ev ok D localL stripL leafL v col)) ∧
      ∀ col r, PreservesRelation op (CoreVisit.DrF Wk Ev ok D localL stripL leafL v col r) := by
  have entry : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w →
      (∀ col, PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D w col)) ∧
        ∀ col r, PreservesRelation op (CoreVisit.entryDir Wk Ev ok D w col r) := by
    intro w hw
    refine ⟨Hn.closed w hw, fun col r => ?_⟩
    have e : CoreVisit.entryDir Wk Ev ok D w col r = fun z =>
        CoreVisit.entryNZ Wk Ev ok D w col z ∧ dirLabel Wk Ev w col z = r.castSucc :=
      funext fun z => propext (entryDir_iff Wk Ev ok D w col r z)
    rw [e]
    exact SymPlGH.Evaluation.Summation.preserves_fibre hmal (Hn.closed w hw col) (Hn.congruent w hw col) _
  rcases hk : coreKind localL stripL leafL v.row.node with _ | _ | _ | _ | _ | _ | _ | _
  · rw [(nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inl hk)).1,
      (nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inl hk)).2]
    exact entry v ⟨hv, Or.inl hk⟩
  · rw [(nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inl hk))).1,
      (nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inl hk))).2]
    exact entry v ⟨hv, Or.inr (Or.inl hk)⟩
  · rw [(nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inr (Or.inl hk)))).1,
      (nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inr (Or.inl hk)))).2]
    exact entry v ⟨hv, Or.inr (Or.inr (Or.inl hk))⟩
  · rw [(nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inr (Or.inr hk)))).1,
      (nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inr (Or.inr hk)))).2]
    exact entry v ⟨hv, Or.inr (Or.inr (Or.inr hk))⟩
  · rw [(nzF_of_kind_child Wk Ev ok D localL stripL leafL v (Or.inl hk)).1,
      (nzF_of_kind_child Wk Ev ok D localL stripL leafL v (Or.inl hk)).2]
    exact entry _ ⟨CoreReached.stripChild hv, Hn.childKind v hv (Or.inl hk)⟩
  · rw [(nzF_of_kind_child Wk Ev ok D localL stripL leafL v (Or.inr hk)).1,
      (nzF_of_kind_child Wk Ev ok D localL stripL leafL v (Or.inr hk)).2]
    exact entry _ ⟨CoreReached.stripChild hv, Hn.childKind v hv (Or.inr hk)⟩
  · have he := nzF_of_kind_empty Wk Ev ok D localL stripL leafL v (Or.inl hk)
    exact ⟨fun col z₁ _ _ h₁ => absurd h₁ (he.1 col z₁), fun col r z₁ _ _ h₁ => absurd h₁ (he.2 col r z₁)⟩
  · have he := nzF_of_kind_empty Wk Ev ok D localL stripL leafL v (Or.inr hk)
    exact ⟨fun col z₁ _ _ h₁ => absurd h₁ (he.1 col z₁), fun col r z₁ _ _ h₁ => absurd h₁ (he.2 col r z₁)⟩

end Native

/-! ## The relations and the fibres of the segment -/

section SegmentFacts

/-- **A label read through an injective code on a preserved support is a congruence** when the label it reads is. -/
theorem coreLabelCongruence_of_injective {N q r r' : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
    {S : (Fin N → Fin q) → Prop} {ℓ : (Fin N → Fin q) → Fin r} {lab' : (Fin N → Fin q) → Fin r'} {φ : Fin r → Fin r'}
    (hS : PreservesRelation op S) (hℓ : LabelCongruence op S ℓ) (hφ : Function.Injective φ)
    (heq : ∀ z, S z → lab' z = φ (ℓ z)) : LabelCongruence op S lab' := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  rw [heq a ha, heq a' ha'] at e₁
  rw [heq b hb, heq b' hb'] at e₂
  rw [heq c hc, heq c' hc'] at e₃
  have h1 : S (SymPlGH.Core.tupleTernaryOperation op a b c) := hS a b c ha hb hc
  have h2 : S (SymPlGH.Core.tupleTernaryOperation op a' b' c') := hS a' b' c' ha' hb' hc'
  rw [heq _ h1, heq _ h2, hℓ a b c a' b' c' ha hb hc ha' hb' hc' (hφ e₁) (hφ e₂) (hφ e₃)]

/-- The fibres of the label congruences from the unions. -/
theorem fibresCong_of_unions {N q r₀ : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
    {rel : ℕ → (Fin N → Fin q) → Prop} {l : FoldDefs r₀} (h : ∀ df ∈ l, df.2 = none) : FibresCong op lab rel l := by
  intro df hdf ref href
  rw [h df hdf] at href
  exact absurd href (by simp)

/-- The unions block consists of unions. -/
theorem unionsBlock_unions {r₀ nb nP nC : ℕ} (sup : Fin nb → List (List ℕ)) (dir : Fin nb → Fin nP → List (List ℕ))
    (out : Fin nb → Fin nC → List (List ℕ)) : ∀ df ∈ unionsBlock (r₀ := r₀) nb nP nC sup dir out, df.2 = none := by
  intro df hdf
  simp only [unionsBlock, block3, List.mem_append, List.mem_ofFn] at hdf
  rcases hdf with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rfl

/-- The fibres block consists of fibres of label congruences. -/
theorem fibresCong_fibresBlock {N q r₀ nb nP nC : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
    {lab : ℕ → (Fin N → Fin q) → Fin r₀} {rel : ℕ → (Fin N → Fin q) → Prop} {B : ℕ} {sup : Fin nb → List (List ℕ)}
    {lb : Fin nb → ℕ} {code : Fin nP → Fin r₀} {out : Fin nb → Fin nC → List (List ℕ)}
    (h : ∀ col : Fin nb, LabelCongruence op (rel (B + col)) (lab (lb col))) :
    FibresCong op lab rel (fibresBlock nb nP nC B sup lb code out) := by
  intro df hdf ref href
  simp only [fibresBlock, block3, List.mem_append, List.mem_ofFn] at hdf
  rcases hdf with (⟨_, rfl⟩ | ⟨p, rfl⟩) | ⟨_, rfl⟩
  · exact absurd href (by simp [unionDef])
  · simp only [fibreDef, Option.mem_def, Option.some.injEq] at href
    subst href
    exact h _
  · exact absurd href (by simp [unionDef])

end SegmentFacts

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
  {op : Fin q → Fin q → Fin q → Fin q} {cls : H → Fin M.blocks → Option (Fin nC)}
  {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
  {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} {rel : ℕ → (Fin N → Fin q) → Prop} {u₀ : CoreVisit.Of Wk}

/-- **The fibres of the nested fold are fibres of label congruences** (Section 12): the directions at the
word subdivisions, whose labels read the labels of the directions of the entries through an injective code. -/
theorem segment_fibresCong (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀)
    {φ : Fin (coreDirN Ev.P + 1) → Fin r₀} (hφ : Function.Injective φ)
    (q start : ℕ)
    (hlabS : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries (u₀, q, start) (v, t, st) →
      v.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D v col z →
          lab (sLab (.comp f g) v.row.off v.row.ρ v.s (coreArmBlock Wk Ev leafL nC carries st f) col) z =
            φ (dirLabel Wk Ev v col z))
    (hrels : RelsAt rel start (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀)) :
    FibresCong op lab rel (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
      (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node q
      u₀.row.off u₀.row.ρ u₀.s start) := by
  have hrels' := hrels
  rw [← walkRels_map carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
    (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
    (CoreVisit.OcF Wk localL stripL leafL oc) Prod.fst (armCL' := CoreVisit.atCL Wk)
    (armCR' := CoreVisit.atCR Wk Ev leafL nC carries) (armTL' := CoreVisit.atTL Wk)
    (armTR' := CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) u₀.row.node (u₀, q, start)] at hrels'
  exact fibresCong_walk Wk.inProgram Wk.outP carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (fun p => p.1.row.off) (fun p => p.1.row.ρ) (fun p => p.1.s) (CoreVisit.atCL Wk)
    (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries)
    M.blocks (coreDirN Ev.P) nC (fun p => CoreVisit.NzF Wk Ev ok D localL stripL leafL p.1)
    (fun p => CoreVisit.DrF Wk Ev ok D localL stripL leafL p.1)
    (fun p => CoreVisit.OcF Wk localL stripL leafL oc p.1)
    (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
    (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
    (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) (u₀, q, start)
    (fun p => p.2.1) (fun p => p.2.2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
    (length_coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
    (length_coreBlkT localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
    (length_coreBlkL localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx)
    (fun _ _ _ _ _ _ _ => fibresCong_of_unions (by
      unfold coreBlkL emptyBlock
      split <;> exact unionsBlock_unions _ _ _))
    (fun p f g hp hc _ bf bg hbf hB => by
      subst hbf
      have hv : CoreReached Wk leafL carries u₀ p.1 :=
        walkVisits_map carries (isLeafC leafL) (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
          (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) Prod.fst
          (node' := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (armCL' := CoreVisit.atCL Wk)
          (armCR' := CoreVisit.atCR Wk Ev leafL nC carries) (armTL' := CoreVisit.atTL Wk)
          (armTR' := CoreVisit.atTR Wk Ev leafL nC carries) (fun _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp
      unfold coreBlkC
      split
      · exact fibresCong_of_unions (unionsBlock_unions _ _ _)
      · rename_i hk
        refine fibresCong_fibresBlock fun col => ?_
        rw [hB.1 col]
        have hkv : coreKind localL stripL leafL p.1.row.node = .strip := by rw [hc]; exact hk
        rw [(nzF_of_kind_entry Wk Ev ok D localL stripL leafL p.1 (Or.inr (Or.inr (Or.inl hkv)))).1]
        exact coreLabelCongruence_of_injective (Hn.closed p.1 ⟨hv, Or.inr (Or.inr (Or.inl hkv))⟩ col)
          (Hn.congruent p.1 ⟨hv, Or.inr (Or.inr (Or.inl hkv))⟩ col) hφ
          (hlabS p.1 p.2.1 p.2.2 f g hp hc hk col)
      · unfold emptyBlock
        exact fibresCong_of_unions (unionsBlock_unions _ _ _))
    (fun _ f g _ _ bf bg _ => fibresCong_of_unions (by
      unfold coreBlkT emptyBlock
      split <;> exact unionsBlock_unions _ _ _))
    u₀.row.node (u₀, q, start) WalkVisits.root rfl q start rfl rfl hrels'

omit [Group H] in
/-- A word subdivision is a strip coupon followed by the identities of the outer words around a node. -/
theorem coreKind_strip_shape {f g : CExpr S} (hk : coreKind localL stripL leafL (.comp f g) = .strip) :
    ∃ l s t w₁ C w₂, f = .table l s t ∧ g = .tensor (.identity w₁) (.tensor C (.identity w₂)) := by
  cases f with
  | table l s t =>
      simp only [coreKind] at hk
      split_ifs at hk with h₁ h₂
      unfold isStripC at h₂
      split at h₂
      · rename_i l' s' t' w₁ C w₂ heq
        simp only [CExpr.comp.injEq] at heq
        exact ⟨l, s, t, w₁, C, w₂, rfl, heq.2⟩
      · exact absurd h₂ Bool.false_ne_true
  | _ =>
      simp only [coreKind] at hk
      split_ifs at hk

/-- **The support of a word subdivision** (Lemma 14.36; Lemma 14.37): the union over the classes `K` of the word
table of its right outer word at the column on the diagonal (`wt`) and the support of the child at the representative
of `K`, from the facts of the pair test (on the diagonal, the support of the child at the image of the column, constant
on the classes), when the word table is the class of the image on the diagonal of the domain at the reached columns and
empty elsewhere, the images lie in classes, and the representative of a class of a block at the lift of the child lies
in the class there (every visible class lives at one lift, so this is asked only of the classes of blocks). -/
theorem stripS_of_native (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀)
    (v : CoreVisit.Of Wk) (f g : CExpr S) (hv : CoreReached Wk leafL carries u₀ v)
    (hc : v.row.node = .comp f g) (hk : coreKind localL stripL leafL (.comp f g) = .strip)
    (wt : Fin M.blocks → Fin nC → ℕ)
    (hwt : ∀ col K z, ok v.row.ρ col → (rel (wt col K) z ↔ D z ∧ dg v z ∧ (colMap v z col).bind
      (cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk v f g)).row.ρ) = some K))
    (hwt0 : ∀ col K z, rel (wt col K) z → ok v.row.ρ col)
    (hcov : ∀ col z b, D z → ok v.row.ρ col → colMap v z col = some b →
      (cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk v f g)).row.ρ b).isSome)
    (hrep : ∀ b K, cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk v f g)).row.ρ b = some K →
      cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk v f g)).row.ρ (repB K) = some K) :
    ∀ col z, CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ K, rel (wt col K) z ∧
        CoreVisit.NzF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) (repB K) z := by
  obtain ⟨l, s, t, w₁, C, w₂, rfl, rfl⟩ := coreKind_strip_shape localL stripL leafL hk
  have hkv : coreKind localL stripL leafL v.row.node = .strip := by rw [hc]; exact hk
  have e1 := nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inr (Or.inl hkv)))
  have hkg : coreKind localL stripL leafL
      (CoreVisit.armCR Wk v (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))).row.node = .outer :=
    rfl
  have e2 := nzF_of_kind_child Wk Ev ok D localL stripL leafL _ (Or.inl hkg)
  have hni : (isLeafC leafL (.comp (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) ||
      occReadNode carries (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = false := rfl
  have hch : CoreReachedE Wk localL stripL leafL carries u₀ _ :=
    ⟨CoreReached.stripChild (WalkVisits.compR hv hc hni), Hn.childKind _ (WalkVisits.compR hv hc hni) (Or.inl hkg)⟩
  intro col z
  rw [e1.1, e2.1]
  constructor
  · intro h
    have hok := h.1
    obtain ⟨hz, hdg, b, hb, hC⟩ := (Hn.strip v _ _ hv hc hk col z).mp h
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (hcov col z b hz hok hb)
    refine ⟨hz, K, (hwt col K z hok).mpr ⟨hz, hdg, by rw [hb, Option.bind_some]; exact hK⟩, ?_⟩
    rw [← Hn.classConst _ hch b (repB K) (by rw [hK, hrep b K hK]) (by rw [hK]; rfl)]
    exact hC
  · rintro ⟨hz, K, hw, hC⟩
    have hok := hwt0 col K z hw
    obtain ⟨-, hdg, hbind⟩ := (hwt col K z hok).mp hw
    cases hb : colMap v z col with
    | none => rw [hb] at hbind; exact absurd hbind (by simp)
    | some b =>
        rw [hb, Option.bind_some] at hbind
        refine (Hn.strip v _ _ hv hc hk col z).mpr ⟨hz, hdg, b, hb, ?_⟩
        rw [Hn.classConst _ hch b (repB K) (by rw [hbind, hrep b K hbind]) (by rw [hbind]; rfl)]
        exact hC

end Segment

end SymPlGH.Evaluation.Odd.Record
