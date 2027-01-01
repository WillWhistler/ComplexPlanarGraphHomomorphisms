module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

/-!
# The diagonal law of the genuine cups and caps of words

Lemma 14.23 (a genuine cup intertwines `Θ_i` with its mate) and Lemma 14.34. On a word `w` of length
`n` the reader layer of a read cup (on `w wᵛ`) or of a
read cap (on `wᵛ w`) is diagonal at the positions `p` when `p k = p (2n - 1 - k)` for every `k < n`: the
two legs of every letter are read at the same position (`TurnDiag`). From the diagonal law of the cups
and caps of letters, the read cup and the read cap of every word vanish off the diagonal
(`readCupT_eq_zero`, `readCapT_eq_zero`): split at the first letter (`readSplit_core`,
`readCapSplit_core`), a slot off the diagonal is off the diagonal of the letter or of the rest.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr Forced OExpr castTarget castSource Letter Word readsOn readsPos wordCup wordCap
  wordCupSplit_target wordCupSplit_source wordCapSplit_source wordCapSplit_mid readCup readCap dualLetter cupRep
  capRep idxList)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The positions of a reader layer on a turn of a word of length `n` are diagonal**: the two legs of
every letter are read at the same position. -/
def TurnDiag (n : ℕ) (p : ℕ → ℕ) : Prop := ∀ k < n, p k = p (n + n - 1 - k)

namespace RecordDatum

/-- Composing with the zero map on the left gives zero. -/
theorem ocomp_zero_left' {u v w : List (Fin R.letters)} (f : R.OMap u v) :
    ocomp laws (0 : R.OMap v w) f = 0 :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.ocomp_zero_left ..

/-- Composing with the zero map on the right gives zero. -/
alias ocomp_zero_right' := SymPlGH.Evaluation.Odd.Record.RecordDatum.ocomp_zero_right

/-- The tensor product with the zero map on the left is zero. -/
alias otensor_zero_left' := SymPlGH.Evaluation.Odd.Record.RecordDatum.otensor_zero_left

/-- The tensor product with the zero map on the right is zero. -/
alias otensor_zero_right' := SymPlGH.Evaluation.Odd.Record.RecordDatum.otensor_zero_right

/-- **A read cup split at a concatenation vanishes when one of its parts does.** -/
theorem readCup_split_zero {lx Ly lxv L Lx : List (Fin R.letters)} (hL : (lx ++ Ly) ++ lxv = L)
    (hs : (lx ++ []) ++ lxv = Lx) (C : OExpr R.signature [] L) (Cx : OExpr R.signature [] Lx)
    (Cy : OExpr R.signature [] Ly) (hFC : Forced R laws C) (hFx : Forced R laws Cx) (hFy : Forced R laws Cy)
    (hv : Expr.value R.letterDim R.signatureMat C = Expr.value R.letterDim R.signatureMat
      (castTarget hL (Expr.comp Cx (castSource hs (Expr.tensor (Expr.tensor (Expr.id lx) Cy) (Expr.id lxv))))))
    (ℓC : Expr.Labels R.Perms R.readerCount C) (ℓx : Expr.Labels R.Perms R.readerCount Cx)
    (ℓy : Expr.Labels R.Perms R.readerCount Cy) (hcC : R.ConsistentNode laws C ℓC)
    (hcx : R.ConsistentNode laws Cx ℓx) (hcy : R.ConsistentNode laws Cy ℓy) (P Px py : ℕ → ℕ)
    (hP : R.Agree L P (fun k => if k < (lx ++ Ly).length then (if k < lx.length then Px k else py (k - lx.length))
      else Px (k - (lx ++ Ly).length + lx.length)))
    (hzero : ocomp laws (oreadsAt laws Lx Px) (R.termOf laws Cx ℓx) = 0 ∨
      ocomp laws (oreadsAt laws Ly py) (R.termOf laws Cy ℓy) = 0) :
    ocomp laws (oreadsAt laws L P) (R.termOf laws C ℓC) = 0 := by
  subst hL hs
  have hF0 : Forced R laws (Expr.comp Cx (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) lx) Cy)
      (Expr.id lxv))) := ⟨hFx, ⟨trivial, hFy⟩, trivial⟩
  let ℓ0 : Expr.Labels R.Perms R.readerCount (Expr.comp Cx (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) lx) Cy) (Expr.id lxv))) :=
    (1 * R.topLabel Cx ℓx, ℓx, ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓy), (1 : R.Perms)))
  have hc0 : R.ConsistentNode laws _ ℓ0 := by
    refine ⟨hcx, ⟨⟨rfl, hcy, ?_⟩, rfl, ?_⟩, rfl⟩
    · change (1 : R.Perms) = 1 * R.topLabel Cy ℓy
      rw [topLabel_forced _ _ hFy hcy, one_mul]
    · change (1 : R.Perms) = 1 * 1
      rw [one_mul]
  have eC : R.termOf laws C ℓC = R.termOf laws (Expr.comp Cx (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) lx) Cy) (Expr.id lxv))) ℓ0 :=
    eq_of_atUnit laws (R.term_leftLinear laws _ _) (R.term_leftLinear laws _ _)
      (unitOf_eq_of_value hFC hF0 hcC hc0 hv)
  have hPa : R.Agree ((lx ++ Ly) ++ lxv) P (R.appendPos (lx ++ Ly) (R.appendPos lx Px py)
      (fun k => Px (k + lx.length))) := by
    intro k hk
    rw [hP k hk]
    simp only [RecordDatum.appendPos]
  rw [eC, termOf_comp_of laws _ _ ℓ0 hc0, termOf_tensor_of laws _ _ _ hc0.2.1, termOf_tensor_of laws _ _ _ hc0.2.1.1,
    termOf_id_of laws _ _ hc0.2.1.1.1, termOf_id_of laws _ _ hc0.2.1.2.1, ocomp_assoc,
    readSplit_core laws lx Ly lxv _ (obimod_termOf laws (leftComm_termOf_forced laws Cy _ hFy hcy)) P Px py hPa,
    ← ocomp_assoc]
  rcases hzero with h | h
  · change ocomp laws _ (ocomp laws (oreadsAt laws ((lx ++ []) ++ lxv) Px) (R.termOf laws Cx ℓx)) = 0
    rw [h, ocomp_zero_right']
  · change ocomp laws (otensor laws (otensor laws (oid laws lx) (ocomp laws (oreadsAt laws Ly py)
      (R.termOf laws Cy ℓy))) (oid laws lxv)) _ = 0
    rw [h, otensor_zero_right', otensor_zero_left', ocomp_zero_left']

/-- **A read cap split at a concatenation vanishes when one of its parts does.** -/
theorem readCap_split_zero {lyv Lx ly L Ly : List (Fin R.letters)} (hL : (lyv ++ Lx) ++ ly = L)
    (hs : (lyv ++ []) ++ ly = Ly) (C : OExpr R.signature L []) (Cx : OExpr R.signature Lx [])
    (Cy : OExpr R.signature Ly []) (hFC : Forced R laws C) (hFx : Forced R laws Cx) (hFy : Forced R laws Cy)
    (hv : Expr.value R.letterDim R.signatureMat C = Expr.value R.letterDim R.signatureMat
      (castSource hL (Expr.comp (Expr.tensor (Expr.tensor (Expr.id lyv) Cx) (Expr.id ly)) (castSource hs.symm Cy))))
    (ℓC : Expr.Labels R.Perms R.readerCount C) (ℓx : Expr.Labels R.Perms R.readerCount Cx)
    (ℓy : Expr.Labels R.Perms R.readerCount Cy) (hcC : R.ConsistentNode laws C ℓC)
    (hcx : R.ConsistentNode laws Cx ℓx) (hcy : R.ConsistentNode laws Cy ℓy) (P Py px : ℕ → ℕ)
    (hP : R.Agree L P (fun k => if k < (lyv ++ Lx).length then (if k < lyv.length then Py k else px (k - lyv.length))
      else Py (k - (lyv ++ Lx).length + lyv.length)))
    (hzero : ocomp laws (R.termOf laws Cx ℓx) (oreadsAt laws Lx px) = 0 ∨
      ocomp laws (R.termOf laws Cy ℓy) (oreadsAt laws Ly Py) = 0) :
    ocomp laws (R.termOf laws C ℓC) (oreadsAt laws L P) = 0 := by
  subst hL hs
  have hF0 : Forced R laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) lyv) Cx)
      (Expr.id ly)) Cy) := ⟨⟨⟨trivial, hFx⟩, trivial⟩, hFy⟩
  let ℓT : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) lyv) Cx)
      (Expr.id ly)) := ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓx), (1 : R.Perms))
  let ℓ0 : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) lyv) Cx) (Expr.id ly)) Cy) :=
    (R.topLabel Cy ℓy * R.topLabel (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) lyv) Cx) (Expr.id ly)) ℓT,
      ℓT, ℓy)
  have hc0 : R.ConsistentNode laws _ ℓ0 := by
    refine ⟨⟨⟨rfl, hcx, ?_⟩, rfl, ?_⟩, hcy, rfl⟩
    · change (1 : R.Perms) = 1 * R.topLabel Cx ℓx
      rw [topLabel_forced _ _ hFx hcx, one_mul]
    · change (1 : R.Perms) = 1 * 1
      rw [one_mul]
  have eC : R.termOf laws C ℓC = R.termOf laws (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) lyv) Cx) (Expr.id ly)) Cy) ℓ0 :=
    eq_of_atUnit laws (R.term_leftLinear laws _ _) (R.term_leftLinear laws _ _)
      (unitOf_eq_of_value hFC hF0 hcC hc0 hv)
  have hPa : R.Agree ((lyv ++ Lx) ++ ly) P (R.appendPos (lyv ++ Lx) (R.appendPos lyv Py px)
      (fun k => Py (k + lyv.length))) := by
    intro k hk
    rw [hP k hk]
    simp only [RecordDatum.appendPos]
  rw [eC, termOf_comp_of laws _ _ ℓ0 hc0, termOf_tensor_of laws _ _ _ hc0.1, termOf_tensor_of laws _ _ _ hc0.1.1,
    termOf_id_of laws _ _ hc0.1.1.1, termOf_id_of laws _ _ hc0.1.2.1, ← ocomp_assoc,
    readCapSplit_core laws lyv Lx ly _ (obimod_termOf laws (leftComm_termOf_forced laws Cx _ hFx hcx)) P Py px hPa]
  rcases hzero with h | h
  · change ocomp laws _ (ocomp laws _ (otensor laws (otensor laws (oid laws lyv)
      (ocomp laws (R.termOf laws Cx ℓx) (oreadsAt laws Lx px))) (oid laws ly))) = 0
    rw [h, otensor_zero_right', otensor_zero_left', ocomp_zero_right', ocomp_zero_right']
  · rw [ocomp_assoc]
    change ocomp laws (ocomp laws (R.termOf laws Cy ℓy) (oreadsAt laws ((lyv ++ []) ++ ly) Py)) _ = 0
    rw [h, ocomp_zero_left']

end RecordDatum

/-! ## Words -/

section Words

variable (lo : Letter → Fin R.letters)

section Cups

variable (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
  (hF : ∀ a, Forced R laws (letterCup a))

/-- The term of the genuine cup of a word at its forced labelling. -/
def cupT (w : Word) : R.OMap [] ((w ++ WordNode.dualWord w).map lo) :=
  R.termOf laws (wordCup lo letterCup w)
    (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF w)).choose

/-- **The term of the read cup of a word at the positions `p`.** -/
def readCupT (w : Word) (p : ℕ → ℕ) : R.OMap [] ((w ++ WordNode.dualWord w).map lo) :=
  RecordDatum.ocomp laws (RecordDatum.oreadsAt laws _ p) (cupT laws lo letterCup hF w)

/-- **The diagonal law of the read cup of a word** (Lemma 14.23 and Section 13): off the diagonal its term vanishes,
when the read cups of the letters do. -/
theorem readCupT_eq_zero (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hletter : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCupT laws lo letterCup hF [a] p = 0) :
    ∀ (w : Word) (p : ℕ → ℕ), ¬ TurnDiag w.length p → readCupT laws lo letterCup hF w p = 0
  | [], _, hn => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) hn
  | a :: w, p, hn => by
    have hw : (WordNode.dualWord w).length = w.length := SymPlGH.Record.Direct.length_dualWord w
    let Px : ℕ → ℕ := fun k => if k < 1 then p k else p (k + (w.length + w.length))
    let py : ℕ → ℕ := fun k => p (k + 1)
    have hz : (Px 0 ≠ Px 1) ∨ ¬ TurnDiag w.length py := by
      by_contra hc
      push Not at hc
      apply hn
      intro k hk
      simp only [List.length_cons] at hk ⊢
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have := hc.1
        simp only [Px, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte] at this
        rw [this]
        congr 1
        omega
      · have := hc.2 (k - 1) (by omega)
        simp only [py] at this
        rw [show k - 1 + 1 = k by omega] at this
        rw [this]
        congr 1
        omega
    refine RecordDatum.readCup_split_zero laws (wordCupSplit_target lo [a] w) (wordCupSplit_source lo [a])
      (wordCup lo letterCup ([a] ++ w)) (wordCup lo letterCup [a]) (wordCup lo letterCup w)
      (forced_wordCup_of lo letterCup hF _) (forced_wordCup_of lo letterCup hF _) (forced_wordCup_of lo letterCup hF _)
      (SymPlGH.Record.Direct.value_wordCup_append cups [a] w) _ _ _
      (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF _)).choose_spec
      (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF _)).choose_spec
      (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF _)).choose_spec p Px py ?_ ?_
    · intro k hk
      simp only [List.length_append, List.length_map, List.length_singleton, hw, SymPlGH.Record.Direct.length_dualWord,
        Px, py] at hk ⊢
      split_ifs with h1 h2 h3 <;> first | rfl | (congr 1; omega)
    · rcases hz with h | h
      · exact Or.inl (hletter a Px h)
      · exact Or.inr (readCupT_eq_zero cups hletter w py h)

end Cups

section Caps

variable (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (hF : ∀ a, Forced R laws (letterCap a))

/-- The term of the genuine cap of a word at its forced labelling. -/
def capT (w : Word) : R.OMap ((WordNode.dualWord w ++ w).map lo) [] :=
  R.termOf laws (wordCap lo letterCap w)
    (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF w)).choose

/-- **The term of the read cap of a word at the positions `p`.** -/
def readCapT (w : Word) (p : ℕ → ℕ) : R.OMap ((WordNode.dualWord w ++ w).map lo) [] :=
  RecordDatum.ocomp laws (capT laws lo letterCap hF w) (RecordDatum.oreadsAt laws _ p)

/-- **The diagonal law of the read cap of a word**: off the diagonal its term vanishes, when the read caps of
the letters do. -/
theorem readCapT_eq_zero (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hletter : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws lo letterCap hF [a] p = 0) :
    ∀ (w : Word) (p : ℕ → ℕ), ¬ TurnDiag w.length p → readCapT laws lo letterCap hF w p = 0
  | [], _, hn => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) hn
  | a :: w, p, hn => by
    have hw : (WordNode.dualWord w).length = w.length := SymPlGH.Record.Direct.length_dualWord w
    let px : ℕ → ℕ := fun k => p (k + w.length)
    let Py : ℕ → ℕ := fun k => if k < w.length then p k else p (k + 2)
    have hz : (px 0 ≠ px 1) ∨ ¬ TurnDiag w.length Py := by
      by_contra hc
      push Not at hc
      apply hn
      intro k hk
      simp only [List.length_cons] at hk ⊢
      by_cases hkw : k < w.length
      · have := hc.2 k hkw
        simp only [Py, hkw, ↓reduceIte, show ¬ (w.length + w.length - 1 - k < w.length) by omega] at this
        rw [this]
        congr 1
        omega
      · have hk' : k = w.length := by omega
        subst hk'
        have := hc.1
        simp only [px] at this
        rw [show 0 + w.length = w.length by omega] at this
        rw [this]
        congr 1
        omega
    refine RecordDatum.readCap_split_zero laws (wordCapSplit_source lo [a] w) (wordCapSplit_mid lo w)
      (wordCap lo letterCap ([a] ++ w)) (wordCap lo letterCap [a]) (wordCap lo letterCap w)
      (forced_wordCap_of lo letterCap hF _) (forced_wordCap_of lo letterCap hF _) (forced_wordCap_of lo letterCap hF _)
      (SymPlGH.Record.Direct.value_wordCap_append caps [a] w) _ _ _
      (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF _)).choose_spec
      (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF _)).choose_spec
      (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF _)).choose_spec p Py px ?_ ?_
    · intro k hk
      simp only [List.length_append, List.length_map, List.length_singleton, hw, SymPlGH.Record.Direct.length_dualWord,
        px, Py] at hk ⊢
      split_ifs with h1 h2 h3 <;> first | rfl | (congr 1; omega)
    · rcases hz with h | h
      · exact Or.inl (hletter a px h)
      · exact Or.inr (readCapT_eq_zero caps hletter w Py h)

end Caps

end Words

/-! ## The diagonal law of the cups and caps of letters over the datum -/

section LetterDiag

open SymPlGH.Record.Direct (CupsGenuine CapsGenuine letterCupOf letterCapOf datumCup datumCap)

variable (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))

/-- The cup of a letter over the datum is forced. -/
theorem forced_letterCupOf (a : Letter) : Forced R laws (letterCupOf lo hdual a) := by
  unfold letterCupOf
  rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
  exact SymPlGH.Record.Direct.naturalCoupon_datumCup laws (lo a)

variable {laws} in
/-- **The genuine cup of a letter in the passages of its word** (Section 15): a matrix of the word `b bᵛ` with the
entries of the cup is the genuine cup of `b`, and conjugated by the passages of its words it is the cup beside the
regular summand, the cup being natural. -/
theorem conjugate_cupRep (genuine : CupsGenuine R) (b : Fin R.letters)
    (V : Matrix (WordIdx R.letterDim [b, R.dual b]) (WordIdx R.letterDim []) L.K)
    (hV : ∀ y x, V y x = cupRep 1 (idxList R.letterDim [b, R.dual b] y) (idxList R.letterDim [] x)) :
    conjugate (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) [b, R.dual b]) V =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q) := by
  have hVc : V = R.cup b := by
    ext ⟨y1, y2, ⟨⟩⟩ ⟨⟩
    rw [hV, genuine]
    by_cases h : y1.val = y2.val
    · simp [cupRep, idxList, h]
    · simp [cupRep, idxList, h, Ne.symm h]
  subst hVc
  have h := RecordDatum.atUnit_ocomplete_of_natural laws (R.cup b) fun q p => by
    rw [wordPassage_c, wordPassage_c]
    exact laws.cup_natural b p q
  rw [RecordDatum.ocomplete, completion_eq_leftExtend, atUnit_leftExtend] at h
  rw [h]
  ext ⟨i, y⟩ ⟨j, x⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

variable {laws} in
/-- **The cup of a letter read at two positions vanishes off the diagonal**, from the diagonal law of the cups
of the datum (Lemma 14.23 and Section 13). -/
theorem cup_letter_core (genuine : CupsGenuine R)
    (cupDiagR : ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
      R.selAt laws [b, R.dual b] (fun k => if k = 0 then i else j) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) = 0)
    (b c : Fin R.letters) (hc : c = R.dual b)
    (V : Matrix (WordIdx R.letterDim [b, c]) (WordIdx R.letterDim []) L.K)
    (hV : ∀ y x, V y x = cupRep 1 (idxList R.letterDim [b, c] y) (idxList R.letterDim [] x))
    (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    R.selAt laws [b, c] p * conjugate (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) [b, c]) V = 0 := by
  subst hc
  rw [conjugate_cupRep genuine b V hV, RecordDatum.selAt_congr laws [b, R.dual b]
    (q := fun k => if k = 0 then p 0 else p 1) (by
      intro k hk
      rcases k with _ | _ | k
      · rfl
      · rfl
      · simp at hk)]
  exact cupDiagR b (p 0) (p 1) hp

end LetterDiag

section LetterDiag2

open SymPlGH.Record.Direct (CupsGenuine CapsGenuine letterCupOf letterCapOf datumCup datumCap)

variable (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))

variable {laws} in
/-- **The read cups of the letters over the datum vanish off the diagonal** (the letter hypothesis of
`readCupT_eq_zero`). -/
theorem readCupT_letter_eq_zero (genuine : CupsGenuine R)
    (cupDiagR : ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
      R.selAt laws [b, R.dual b] (fun k => if k = 0 then i else j) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) = 0)
    (a : Letter) (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    readCupT laws lo (letterCupOf lo hdual) (forced_letterCupOf laws lo hdual) [a] p = 0 := by
  have hl : R.LeftLinear (readCupT laws lo (letterCupOf lo hdual) (forced_letterCupOf laws lo hdual) [a] p) :=
    R.leftLinear_compNode laws (RecordDatum.obimod_oreadsAt laws _ _).1 _
  rw [R.eq_leftExtend_atUnit laws hl]
  have hc := (exists_consistent_forced (laws := laws) _
    (forced_wordCup_of lo (letterCupOf lo hdual) (forced_letterCupOf laws lo hdual) [a])).choose_spec
  have hu := unitOf_forced (laws := laws) _ _ (forced_wordCup_of lo (letterCupOf lo hdual)
    (forced_letterCupOf laws lo hdual) [a]) hc
  have hV := SymPlGH.Record.Direct.mapRep_wordCup (mapRep_letterCupOf lo hdual genuine) [a]
  have core := cup_letter_core genuine cupDiagR (lo a) (lo (dualLetter a)) (hdual a) _ hV p hp
  change leftExtend _ (atUnit _ (RecordDatum.ocomp laws _ _)) = 0
  rw [RecordDatum.ocomp, atUnit_compNode, RecordDatum.atUnit_oreadsAt]
  change leftExtend _ (_ * R.unitOf laws (wordCup lo (letterCupOf lo hdual) [a]) _) = 0
  rw [hu]
  exact (congrArg _ core).trans (R.leftExtend_zero laws)

end LetterDiag2

section CapLetterDiag

open SymPlGH.Record.Direct (CupsGenuine CapsGenuine letterCupOf letterCapOf datumCup datumCap)

variable (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))

variable {laws} in
/-- **The cap of a letter read at two positions vanishes off the diagonal**, from the diagonal law of the caps
of the datum. -/
theorem cap_letter_core (genuine : CapsGenuine R)
    (capDiagR : ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cap b p q)) *
        R.selAt laws [R.dual b, b] (fun k => if k = 0 then i else j) = 0)
    (b c : Fin R.letters) (hc : c = R.dual b)
    (V : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c, b]) L.K)
    (hV : ∀ y x, V y x = capRep 1 (idxList R.letterDim [] y) (idxList R.letterDim [c, b] x))
    (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    conjugate (wordPassage (R.refPassage laws) [c, b]) (wordPassage (R.refPassage laws) []) V *
      R.selAt laws [c, b] p = 0 := by
  subst hc
  have hVc : V = R.cap b := by
    ext ⟨⟩ ⟨x1, x2, ⟨⟩⟩
    rw [hV, genuine]
    by_cases h : x1.val = x2.val
    · simp [capRep, idxList, h]
    · simp [capRep, idxList, h, Ne.symm h]
  subst hVc
  have hconj : conjugate (wordPassage (R.refPassage laws) [R.dual b, b]) (wordPassage (R.refPassage laws) [])
      (R.cap b) = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cap b p q) := by
    have h := RecordDatum.atUnit_ocomplete_of_natural laws (R.cap b) fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact laws.cap_natural b p q
    rw [RecordDatum.ocomplete, completion_eq_leftExtend, atUnit_leftExtend] at h
    rw [h]
    ext ⟨i, y⟩ ⟨j, x⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hconj, RecordDatum.selAt_congr laws [R.dual b, b] (q := fun k => if k = 0 then p 0 else p 1) (by
    intro k hk
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp at hk)]
  exact capDiagR b (p 0) (p 1) hp

variable {laws} in
/-- **The read caps of the letters over the datum vanish off the diagonal** (the letter hypothesis of
`readCapT_eq_zero`). -/
theorem readCapT_letter_eq_zero (genuine : CapsGenuine R)
    (capDiagR : ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cap b p q)) *
        R.selAt laws [R.dual b, b] (fun k => if k = 0 then i else j) = 0)
    (a : Letter) (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    readCapT laws lo (letterCapOf lo hdual) (forced_letterCapOf (laws := laws) lo hdual) [a] p = 0 := by
  have hl : R.LeftLinear (readCapT laws lo (letterCapOf lo hdual) (forced_letterCapOf (laws := laws) lo hdual) [a] p) :=
    R.leftLinear_compNode laws (R.term_leftLinear laws _ _) _
  rw [R.eq_leftExtend_atUnit laws hl]
  have hc := (exists_consistent_forced (laws := laws) _
    (forced_wordCap_of lo (letterCapOf lo hdual) (forced_letterCapOf (laws := laws) lo hdual) [a])).choose_spec
  have hu := unitOf_forced (laws := laws) _ _ (forced_wordCap_of lo (letterCapOf lo hdual)
    (forced_letterCapOf (laws := laws) lo hdual) [a]) hc
  have hV := SymPlGH.Record.Direct.mapRep_wordCap (mapRep_letterCapOf lo hdual genuine) [a]
  have core := cap_letter_core genuine capDiagR (lo a) (lo (dualLetter a)) (hdual a) _ hV p hp
  change leftExtend _ (atUnit _ (RecordDatum.ocomp laws _ _)) = 0
  rw [RecordDatum.ocomp, atUnit_compNode, RecordDatum.atUnit_oreadsAt]
  change leftExtend _ (R.unitOf laws (wordCap lo (letterCapOf lo hdual) [a]) _ * _) = 0
  rw [hu]
  exact (congrArg _ core).trans (R.leftExtend_zero laws)

end CapLetterDiag

end SymPlGH.Evaluation.Odd.Record
