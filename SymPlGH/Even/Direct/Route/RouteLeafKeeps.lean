module

public import SymPlGH.Even.Direct.RailCap
public import SymPlGH.Even.Direct.RecordIdentify
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Even.Direct.Route.RouteLiftedNodeInputs

/-!
# The selected parts kept at the leaves of the walk of the route

Section 14 (the coupons carrying positions keep the selected parts; an
occurrence of kind F is read by a reader layer at its output, and a reader layer keeps the selected parts from every
input position, so the composite keeps them whatever the occurrence does), Section 13 and Lemma 14.24, read at the
lifts of the letters (Section 13).

A leaf of the evaluator over the expansion with unread rail caps keeps the selected parts at the lifts
(`routeLeaf_keepsSelL_easy`) when it is an identity (`keepsSelL_id`), a reader or a layer of readers, which keep them
from every input position (`selAllL_reads`, `keepsSelL_readsOn`), an occurrence read at its output or a read cup, a
node followed by a reader layer (`keepsSelL_comp_reads`), a cap, whose output word is empty (`keepsSelL_of_nil`), or an
occurrence of a coupon carrying positions (`CouponSelL`); the occurrences reached outside the island cores and their
reader layers carry positions where the island-aware condition of the occurrences holds (`CExpr.OccReadOI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Keeps

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

/-- **A node with an empty output word keeps the selected parts at lifts**: the selection of the empty word is the
identity. -/
theorem keepsSelL_of_nil {u : List (Fin R₀.letters)} (e : OExpr R₀.signature u []) :
    T.KeepsSelL readers hreaders couponOutL laws mat A act e := fun _ _ _ _ _ => by
  unfold LiftedLetters.SelMapL
  rw [T.selAtL_nil, Matrix.one_mul]

variable (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
    (couponOutL ρ k g tu).letters = R₀.signature.output k)
  (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)

include couponLetters hA hT hR in
/-- **A layer of readers keeps the selected parts at lifts** (`selAllL_reads` at the input positions). -/
theorem keepsSelL_readsOn (ls : List (Fin R₀.letters)) :
    T.KeepsSelL readers hreaders couponOutL laws mat A act (readsOn (S := R₀.signature) ls) :=
  fun ρ ℓ tu htu hc => T.selAllL_reads couponLetters hA hT hR ρ (readsOn ls) (isReads_readsOn ls) ℓ hc tu htu tu.pos

variable {lo : Letter → Fin R₀.letters} {hdual : ∀ a, lo (dualLetter a) = R₀.dual (lo a)} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))} {ws : WordProgram}
  {carries : Fin R₀.signature.coupons → Bool} {island : CExpr R₀.signature → Bool}

include couponLetters hA hT hR in
/-- **The leaves of the evaluator other than the table entries and the island cores keep the selected parts at
lifts** (Section 13 and Lemma 14.24) over the expansion with unread rail caps, where the island-aware condition of the
occurrences holds: an identity, a reader, a layer of readers, a read cup (the genuine cups of the letters followed by
a reader layer), a cap (an empty output word), an occurrence of a coupon carrying positions, and an occurrence read at
its output (the coupon followed by a reader layer). -/
theorem routeLeaf_keepsSelL_easy (couponSel : T.CouponSelL readers hreaders couponOutL laws mat A act carries) :
    ∀ g : CExpr R₀.signature, IsEvalLeaf carries island g → island g = false → (∀ l a b, g ≠ .table l a b) →
      CExpr.OccReadOI carries island g → ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws g = some (E, qs) →
        T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2 := by
  intro g hg hi ht ho E qs hE
  cases g with
  | occ k =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact fun ρ ℓ tu htu hc => couponSel k ho ρ ℓ tu htu hc
  | read a =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact fun ρ ℓ tu htu hc => T.selAllL_reads couponLetters hA hT hR ρ (Expr.read (S := R₀.signature) a) trivial ℓ
        hc tu htu tu.pos
  | select ls =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact keepsSelL_readsOn T readers hreaders couponOutL couponLetters hA hT hR ls
  | identity w =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact T.keepsSelL_id hA _
  | cup w =>
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact T.keepsSelL_comp_reads couponLetters hA hT hR _ _ (isReads_readsOn _)
  | cap w =>
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE
      obtain ⟨e, -, hEe⟩ := hE
      simp only [Prod.mk.injEq] at hEe
      obtain ⟨rfl, -⟩ := hEe
      exact keepsSelL_of_nil T readers hreaders couponOutL e
  | table l a b => exact absurd rfl (ht l a b)
  | tensor f g => exact hg.elim
  | comp f g =>
      have hor : occReadNode carries f g = true := by
        have h' : (island (.comp f g) || occReadNode carries f g) = true := hg
        rw [hi, Bool.false_or] at h'
        exact h'
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hor
      have hE₀ := hE
      simp only [CExpr.expandVars] at hE₀
      by_cases hv : ls = R₀.signature.output k
      · rw [dite_eq_left_of_eq_true (eq_true hv)] at hE₀
        simp only [Option.some.injEq, Prod.mk.injEq] at hE₀
        obtain ⟨rfl, -⟩ := hE₀
        exact T.keepsSelL_comp_reads couponLetters hA hT hR _ _ ((isReads_castSource hv _).mpr (isReads_readsOn ls))
      · rw [dite_eq_right_of_eq_false (eq_false hv)] at hE₀
        exact absurd hE₀ (by simp)

end Keeps

/-! ## Off the summed letters at the lifts, on output words off the summed letters -/

section Summed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)

include hsm in
/-- **On an output word off the summed letters, a map keeping the selected parts off the summed letters at lifts keeps
them** (Lemmas 14.36 and 14.37 at the lifts; `selMap_of_selMapS` read on the coordinates of the
typed words): the readers of an
untyped word at a lift are those of its typed word, whose letters are off the summed letters where those of the
untyped word are. -/
theorem selMapL_of_selMapSL (laws : RT.Laws) {u v : List (Fin R₀.letters)} (hn : ∀ a ∈ v, sm a = false) (l l' : H)
    {X : Matrix (RT.Reg × WordIdx T.dim v) (RT.Reg × WordIdx T.dim u) L.K} {p q : ℕ → ℕ}
    (h : T.SelMapSL laws sm X l p l' q) : T.SelMapL laws X l p l' q := by
  let ev : RT.Reg × WordIdx T.dim v ≃ RT.Reg × WordIdx RT.letterDim (T.word v l') :=
    (Equiv.refl RT.Reg).prodCongr (T.wordEquiv v l').symm
  let eu : RT.Reg × WordIdx T.dim u ≃ RT.Reg × WordIdx RT.letterDim (T.word u l) :=
    (Equiv.refl RT.Reg).prodCongr (T.wordEquiv u l).symm
  let X' : Matrix (RT.Reg × WordIdx RT.letterDim (T.word v l')) (RT.Reg × WordIdx RT.letterDim (T.word u l)) L.K :=
    X.submatrix ev.symm eu.symm
  have hX : X = X'.submatrix ev eu := by
    ext i j
    simp [X']
  have hsel : ∀ r : ℕ → ℕ, T.selAtL laws v l' r = (RT.selAt laws (T.word v l') r).submatrix ev ev := fun _ => rfl
  have hselu : T.selAtL laws u l p = (RT.selAt laws (T.word u l) p).submatrix eu eu := rfl
  have hS : SelMapS laws smT X' p q := by
    intro r hr
    have h0 := h r (fun hag => hr ((T.agreeS_word_iff sm smT hsm v l' q r).mpr hag))
    rw [hsel r, hselu, hX, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at h0
    have h1 := congrArg (fun M => M.submatrix ev.symm eu.symm) h0
    simpa using h1
  have hn' : ∀ a ∈ T.word v l', smT a = false := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hk' : k < v.length := by rwa [T.length_word] at hk
    rw [T.smT_word_getElem sm smT hsm v l' k hk hk']
    exact hn _ (List.getElem_mem hk')
  have hM := selMap_of_selMapS hn' hS
  unfold RecordDatum.SelMap at hM
  unfold LiftedLetters.SelMapL
  rw [hsel q, hselu, hX, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hM]

variable {laws : RT.Laws} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

include hsm in
/-- **A node keeping the selected parts off the summed letters at lifts keeps them on an output word off the summed
letters** (Lemmas 14.36 and 14.37: the rails are never selected at a block). -/
theorem keepsSelL_of_keepsSelSL {u v : List (Fin R₀.letters)} (hn : ∀ a ∈ v, sm a = false)
    {e : OExpr R₀.signature u v} (h : T.KeepsSelSL laws sm hreaders couponOutL mat A act e) :
    T.KeepsSelL R₀.readerCount hreaders couponOutL laws mat A act e :=
  fun ρ ℓ tu htu hc => selMapL_of_selMapSL T sm smT hsm laws hn _ _ (h ρ ℓ tu htu hc)

end Summed

end SymPlGH.Record.Direct
