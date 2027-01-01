module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSortReaders
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCodesGood
public import SymPlGH.Evaluation.Ordinary.Record.Q.QDtXMats
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixAbsorb
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FramesGlue

/-!
# The codes of the printed templates have their readers on the sort letters

The readers are placed at the half-edges; the tests, the copies and the
comparisons of the prefix states (Lemmas 17.26 and 17.27).

The atoms of an expression with labelled references are those of the expression with any references, up to the
references (`atoms_decorateL_fst`). The readers of the compiled expression read sort letters, so the atoms of a
prefix of whole groups have their readers on the sort letters (`readerSort_prefixExpr`), and so do the codes of the
tests, of the copies, of the lifts and of the comparisons of such atoms (`sortReaders_testAtoms`,
`sortReaders_copyAtoms`, `sortReaders_liftAtoms`, `sortReaders_qCmpExpr`), the cups of the rotations being cups.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

section AtomsFst

variable {n : ℕ} {S : CouponSignature n} {nC : ℕ} (f fr : ℕ → TagRefsL nC) (f' : ℕ → TagRefs)

/-- **The atoms of an expression with labelled references are those of the expression with any references**, up to
the references. -/
theorem atoms_decorateL_fst : ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ),
    (PExpr.atoms (decorateL f fr e i t)).map Prod.fst = (PExpr.atoms (decorate f' e i t)).map Prod.fst
  | _, _, .coupon k, i, t => by
    simp only [decorateL, decorate, atoms_castP, PExpr.atoms, List.map_cons, List.map_nil]
  | _, _, .id w, _, _ => rfl
  | _, _, .read a, i, t => by
    simp only [decorateL, decorate, atoms_castP, PExpr.atoms, List.map_cons, List.map_nil]
  | _, _, .comp e₁ e₂, i, t => by
    simp only [decorateL, decorate, PExpr.atoms, List.map_append]
    rw [atoms_decorateL_fst e₁ i t, atoms_decorateL_fst e₂ (i + couponCount e₁) (t + tagCount e₁)]
  | _, _, .tensor e₁ e₂, i, t => by
    simp only [decorateL, decorate, PExpr.atoms, List.map_append]
    rw [atoms_decorateL_fst e₁ i t, atoms_decorateL_fst e₂ (i + couponCount e₁) (t + tagCount e₁)]

end AtomsFst

namespace Ribbon

section Prefix

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The readers among the atoms of the compiled expression are readers of sort letters.** -/
theorem sort_of_compiledAtomsS (groups : List (Group N W)) :
    ∀ b ∈ compiledAtomsS ρ cfg groups, ∀ x : Fin T.letters, b.1 = Fin.natAdd T.signature.coupons x →
      IsSortT ρ x := by
  intro b hb x hx
  obtain ⟨⟨w, op, refs, t⟩, hr, rfl⟩ := List.mem_map.mp hb
  cases op with
  | read a =>
    have ha : ρ.letter a = x := (Fin.natAdd_inj _).mp hx
    rw [← ha]
    exact compiledOpsS_read_sort ρ cfg groups _ hr a rfl
  | role k =>
    exact absurd hx (Fin.ne_of_val_ne (by simp [opAtom]; omega))

/-- **The atoms of a prefix of whole groups have their readers on the sort letters**, when the layers of all the
groups run from `[A]` to the empty word. -/
theorem readerSort_prefixExpr (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    {w : List (CompiledLetter N)} (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    ∀ a ∈ PExpr.atoms (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
      (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e) 0 0),
      ∀ x : Fin T.letters, a.1 = Fin.natAdd T.signature.coupons x → IsSortT ρ x := by
  intro a ha x hx
  have hm : a.1 ∈ (PExpr.atoms (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ e) 0 0)).map
      Prod.fst := by
    rw [← atoms_decorateL_fst (compiledRefsL ρ (stdConfig ρ.words) groups)
      (compiledReaderRefsL ρ (stdConfig ρ.words) groups)]
    exact List.mem_map_of_mem ha
  obtain ⟨b, hb', hba⟩ := List.mem_map.mp hm
  exact sort_of_compiledAtomsS ρ (stdConfig ρ.words) groups b
    (atoms_prefixExpr_sub ρ (stdConfig ρ.words) groups hfit j e hb b hb') x (hba.trans hx)

end Prefix

section Codes

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- **A labelled atom has its reader on a sort letter**: at the atom of a reader the letter is a sort letter. -/
def ReaderSortA (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) : Prop :=
  ∀ x : Fin T.letters, a.1 = Fin.natAdd T.signature.coupons x → IsSortT ρ x

/-- The code of a copy of a labelled atom with its reader on a sort letter has its readers on the sort letters. -/
theorem sortReaders_lift (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) (h : ReaderSortA ρ a) :
    SortReaders ρ (qLiftAtom a : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N)) :=
  fun x hx => h x (Fin.castAdd_injective _ _ hx)

variable {u v : List (Fin T.letters)}

/-- **The codes of the tests of atoms with their readers on the sort letters have their readers on the sort
letters.** -/
theorem sortReaders_testAtoms
    (P : PExpr (RefAtomL (withReaders T.signature) (1 + 2 * N)) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) u v) (hP : ∀ a ∈ PExpr.atoms P, ReaderSortA ρ a) :
    ∀ o ∈ PExpr.atoms (PExpr.comp (PExpr.embedR P) (PExpr.reflectR P)), SortReaders ρ (qTestOc o).2 := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · rw [atoms_embedR] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact sortReaders_lift ρ a (hP a ha)
  · obtain ⟨a, ha, rfl⟩ := atoms_reflectR P o h
    exact sortReaders_lift ρ a (hP a ha)

/-- **The codes of the copies of atoms with their readers on the sort letters have their readers on the sort
letters.** -/
theorem sortReaders_copyAtoms
    (P : PExpr (RefAtomL (withReaders T.signature) (1 + 2 * N)) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) u v) (hP : ∀ a ∈ PExpr.atoms P, ReaderSortA ρ a) :
    ∀ o ∈ PExpr.atoms (PExpr.comp (PExpr.embedR (PExpr.copyAt true P)) (PExpr.reflectR (PExpr.copyAt false P))),
      SortReaders ρ (qCopyOc o).2 := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · rw [atoms_embedR, atoms_copyAt] at h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact sortReaders_lift ρ _ (hP a ha)
  · obtain ⟨c, hc, rfl⟩ := atoms_reflectR _ o h
    rw [atoms_copyAt] at hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact sortReaders_lift ρ _ (hP a ha)

/-- **The codes of the lifts of atoms with their readers on the sort letters have their readers on the sort
letters.** -/
theorem sortReaders_liftAtoms
    (P : PExpr (RefAtomL (withReaders T.signature) (1 + 2 * N)) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) u v) (hP : ∀ a ∈ PExpr.atoms P, ReaderSortA ρ a) :
    ∀ o ∈ PExpr.atoms P, SortReaders ρ
      (qLiftAtom o : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N)) :=
  fun o ho => sortReaders_lift ρ o (hP o ho)

/-- The rotation codes have sorted readers. -/
theorem sortReaders_qRotCodes (ctx : List (LabRef (1 + 2 * N))) (legs : List (QLeg T.letters (1 + 2 * N)))
    (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, SortReaders ρ p.2.2) : ∀ p ∈ qRotCodes ctx legs Lc, SortReaders ρ p.2.2 := by
  intro p hp
  simp only [qRotCodes, shiftSlots, List.mem_append, List.mem_map, List.mem_reverse] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨rest, g, rfl⟩ := mem_tailsMap _ _ q hq
    exact sortReaders_cup ρ _ g.2.1 rfl
  · exact h q hq
  · obtain ⟨rest, g, rfl⟩ := mem_tailsMap _ _ q hq
    exact sortReaders_cup ρ _ g.2.1 rfl

/-- The flipped codes have sorted readers. -/
theorem sortReaders_qFlipCodes (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, SortReaders ρ p.2.2) : ∀ p ∈ qFlipCodes Lc, SortReaders ρ p.2.2 := by
  intro p hp
  simp only [qFlipCodes, List.mem_map, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- Shifting slots preserves sorted readers. -/
theorem sortReaders_shiftSlots (k : ℕ)
    (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, SortReaders ρ p.2.2) : ∀ p ∈ shiftSlots k Lc, SortReaders ρ p.2.2 := by
  intro p hp
  simp only [shiftSlots, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- **The coded layers of a comparison of atoms with their readers on the sort letters have their readers on the sort
letters.** -/
theorem sortReaders_qCmpCodes (P : List (ℕ × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))))
    (legsL legsU : List (QLeg T.letters (1 + 2 * N))) (hP : ∀ p ∈ P, ReaderSortA ρ p.2) :
    ∀ p ∈ (qCmpCodes P legsL legsU : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))),
      SortReaders ρ p.2.2 := by
  have hC : ∀ (g : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) →
      Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)),
      ∀ p ∈ (qCopyCodes (nL := T.letters) g P), (∀ a, (g a).1 = a.1) → SortReaders ρ p.2.2 := by
    intro g p hp hg
    simp only [qCopyCodes, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact sortReaders_lift ρ _ fun x hx => hP q hq x ((hg q.2).symm.trans hx)
  intro p hp
  simp only [qCmpCodes, List.mem_append] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · exact hC _ p h1 fun _ => rfl
  · refine sortReaders_shiftSlots ρ _ _ (sortReaders_qRotCodes ρ _ _ _ ?_) p h2
    intro q hq
    exact hC _ q hq fun _ => rfl
  · refine sortReaders_shiftSlots ρ _ _ (sortReaders_qFlipCodes ρ _ (sortReaders_qRotCodes ρ _ _ _ ?_)) p h3
    intro q hq
    exact hC _ q hq fun _ => rfl
  · refine sortReaders_qFlipCodes ρ _ ?_ p h4
    intro q hq
    exact hC _ q hq fun _ => rfl

variable [NeZero T.letters] (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))

include hsd in
/-- **The codes of a comparison of atoms with their readers on the sort letters have their readers on the sort
letters.** -/
theorem sortReaders_qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (hP : ∀ a ∈ PExpr.atoms P, ReaderSortA ρ a) :
    ∀ o ∈ PExpr.atoms (qCmpExpr ρ Lx Ux r P), SortReaders ρ o.2 := by
  intro o ho
  rw [← slotAtoms_atoms s, slotAtoms_qCmpExpr ρ s hsd] at ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
  refine sortReaders_qCmpCodes ρ _ _ _ (fun q hq => hP q.2 ?_) p hp
  rw [← slotAtoms_atoms s]
  exact List.mem_map_of_mem hq

end Codes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
