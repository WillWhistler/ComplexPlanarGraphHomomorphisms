module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSites
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesBank
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree
public import SymPlGH.Paper.Section14RecordPlusEntryConversion

/-!
# The bank leg of the private reading at a detached site (Section 14.10; proof of Lemma 14.23)

The expansion of a detached tree in `D⁺` begins with its inclusion read on the leg of its bank wire, and its
evaluation with the same leg. When the leg reads, the public reading compatible at a right lift reads the position of
the input there (`bankLeg_pos_public`), and the private variable of the leg is the public one (the bank start of the
island sites). So the private bank leg reads the position of the input (`bankLeg_pos`), the clause of the bank leg in
`flowHypsL_islandEval`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (wsX : WordProgram)
  (letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount)
  (carries : Fin P.R.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount)

/-- **A public reading compatible at a right lift reads the position of the input at a reading bank leg** of the
inclusion of a detached tree. -/
theorem bankLeg_pos_public (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (x : Letter)
    (v : Word) (a : Fin P.R.letters) (hleg : lg 0 x = .read a) (R : CExpr P.R.signature) (ρ : H)
    (ys ts : List (Fin d)) (σ : TSel P.R.readerCount) (hlen : 1 ≤ ys.length)
    (hpub : T.StrandCompatibleCL hreaders code act inProgram outP X wsX letterCup couponOutL carries tabC tabF ρ
      (.comp (Cat.wrapOcc ws lg k [x] v) R) ys ts σ) :
    σ.pos 0 = slotVal ys 0 := by
  unfold PlusCatalogue.wrapOcc at hpub
  have hr : Cat.readsAt ws lg 0 [x] = .tensor (.read a) (.identity (Cat.emptyAddr ws, false)) := by
    simp [PlusCatalogue.readsAt, hleg]
  rw [hr] at hpub
  simp only [LiftedLetters.StrandCompatibleCL, occReadNode, occReadLeg, Bool.or_false, Bool.false_eq_true,
    ite_false] at hpub
  have h1 := hpub.1.1
  have hc : topCL code act inProgram outP (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false))
      (List.drop (nVars (CExpr.read (S := P.R.signature) a))
        (List.take (nVars ((CExpr.read (S := P.R.signature) a).tensor (CExpr.identity (Cat.emptyAddr ws, false))))
          (List.take (nVars (((CExpr.read (S := P.R.signature) a).tensor (CExpr.identity (Cat.emptyAddr ws, false))).comp
            ((CExpr.occ k).comp (Cat.readsAt ws lg [x].length v)))) ys))) ρ = 1 := rfl
  rw [hc, LiftedLetters.moveSel_one] at h1
  have hn1 : nVars (CExpr.read (S := P.R.signature) a) = 1 := rfl
  have hn2 : nVars ((CExpr.read (S := P.R.signature) a).tensor (CExpr.identity (Cat.emptyAddr ws, false))) = 1 := rfl
  simp only [List.head?_take, hn1, hn2, Nat.one_ne_zero, if_false] at h1
  rw [nVars_comp] at h1
  simp only [hn2, Nat.add_eq_zero_iff, Nat.one_ne_zero, false_and, if_false] at h1
  obtain ⟨y0, ys0, rfl⟩ : ∃ y0 ys0, ys = y0 :: ys0 := by
    cases ys with
    | nil => simp at hlen
    | cons y0 ys0 => exact ⟨y0, ys0, rfl⟩
  simp only [List.head?_cons] at h1
  rw [TSel.pos_take' _ (by show 0 < 1; omega)] at h1
  rw [h1.1]
  rfl

/-- **The private bank leg reads the position of the input** at a detached site: the public reading compatible at a
right lift reads it at the same leg of the inclusion, and the private variable of the leg is the public one. -/
theorem bankLeg_pos (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)
    (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (x cT cF : Letter) (a₀ : Fin P.R.letters)
    (hx : lg 0 x = .read a₀) (hT : ∃ p, lg 1 cT = .identity p) (hF : ∃ p, lg 2 cF = .identity p)
    (a b g : CExpr P.R.signature) (e : ℕ × Bool) (l : ℕ) (pN root : ℕ × Bool) (core : CExpr P.R.signature)
    (ρ : H) (ys ys' ts : List (Fin d)) (σ : TSel P.R.readerCount) (hlen : 1 ≤ ys.length)
    (hpub : T.StrandCompatibleCL hreaders code act inProgram outP X wsX letterCup couponOutL carries tabC tabF ρ
      (.comp (Cat.wrapOcc ws lg k [x] [cT, cF]) (.comp (.tensor a b) g)) ys ts σ)
    (hsrc : SrcMatch (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF]) (.comp (.tensor a b) g))
        (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x]) (.comp (.table l pN root) core)))).1 ys ys') :
    σ.pos 0 = slotVal ys' 0 := by
  rw [bankLeg_pos_public Cat ws T hreaders code act inProgram outP X wsX letterCup couponOutL carries tabC tabF lg k x
    [cT, cF] a₀ hx _ ρ ys ts σ hlen hpub]
  rw [islandSitesB_detached Cat ws X wsX fc c₁ lg hlg k hk x cT cF (Or.inl ⟨a₀, hx⟩) hT hF a b g e l pN root core]
    at hsrc
  have hb := reflSites_bankLeg (d := d) X wsX (l := lg 0 x) (Or.inl ⟨a₀, hx⟩) (Cat.emptyAddr ws, false)
  have hr : Cat.readsAt ws lg 0 [x] = .tensor (lg 0 x) (.identity (Cat.emptyAddr ws, false)) := rfl
  rw [← hr] at hb
  have hread : isReadLeg (lg 0 x) = true := by rw [hx]; rfl
  rw [hread] at hb
  have h1 := congrArg Prod.fst hb
  simp only [if_true] at h1
  have := hsrc 0 0 (by simp only [h1]; rfl)
  simp only [slotVal, this]

omit [Group H] in
/-- **The reader values of the private reading are in range** at a site: a private reader variable with a source is
the public variable there, a reader of the same letter whose value is in range; one without a source (an added read)
is in range by its own value. -/
theorem privRanges_of_src {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} (e e' : CExpr S)
    (src : List (Option ℕ)) (ys ys' : List (Fin d)) (hsrc : SrcMatch src ys ys')
    (hkind : ∀ (j i : ℕ) (a : Fin n), src[j]? = some (some i) → (CExpr.varKinds e')[j]? = some (some a) →
      (CExpr.varKinds e)[i]? = some (some a))
    (hpub : ∀ (i : ℕ) (a : Fin n), (CExpr.varKinds e)[i]? = some (some a) → slotVal ys i < readers a)
    (hadd : ∀ (j : ℕ) (a : Fin n), (CExpr.varKinds e')[j]? = some (some a) → (∀ i : ℕ, src[j]? ≠ some (some i)) →
      slotVal ys' j < readers a) :
    ∀ (j : ℕ) (a : Fin n), (CExpr.varKinds e')[j]? = some (some a) → slotVal ys' j < readers a := by
  intro j a hj
  by_cases hs : ∃ i, src[j]? = some (some i)
  · obtain ⟨i, hi⟩ := hs
    have hv : slotVal ys' j = slotVal ys i := by simp only [slotVal, hsrc j i hi]
    rw [hv]
    exact hpub i a (hkind j i a hi hj)
  · exact hadd j a hj fun i hi => hs ⟨i, hi⟩

/-- **The turn origins of a site carry one value** (the fact (R2) of `IslandReadings`) when every public turn origin
of an output letter has a private turn origin matched to it (`M`, the turn clause of the origin correspondence) and
matched turn slots carry one value (the agreement of the walks of the two readings). -/
theorem islandTurns_of_match {d' : ℕ}
    (K : ℕ) (orig orig' : List PosSrc) (ts ts' : List (Fin d')) (M : ℕ → ℕ → Prop)
    (hM : ∀ k < K, ∀ i, orig.getD k .occOut = .turn i → ∃ i', orig'.getD k .occOut = .turn i' ∧ M i i')
    (hval : ∀ i i', M i i' → slotVal ts' i' = slotVal ts i) :
    ∀ k < K, ∀ i, orig.getD k .occOut = .turn i →
      ∃ i', orig'.getD k .occOut = .turn i' ∧ slotVal ts' i' = slotVal ts i := by
  intro k hk i hi
  obtain ⟨i', hi', hm⟩ := hM k hk i hi
  exact ⟨i', hi', hval i i' hm⟩

/-- **An added variable of the converted tuple takes the value of the proposal** (a private variable with no source). -/
theorem getElem?_fillTuple_added (dflt : Fin d) (src : List (Option ℕ)) (y w : List (Fin d)) {j : ℕ}
    (hj : src[j]? = some none) (hw : j < w.length) : (fillTuple dflt src y w)[j]? = w[j]? := by
  simp only [fillTuple, List.getElem?_mapIdx, hj, Option.map_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]

end SymPlGH.Paper.Section14Record
