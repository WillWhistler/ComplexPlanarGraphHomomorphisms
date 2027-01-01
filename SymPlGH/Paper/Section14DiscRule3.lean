module

public import SymPlGH.Paper.Section14DiscBendRows
public import SymPlGH.Evaluation.Odd.Record.LoopTransport
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCoupon
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix
public import SymPlGH.Evaluation.Odd.Record.Row.RowWordCups

/-!
# Rule 3: bends (Lemma 14.52)

In the labelled frame of Section 14.10 (lifted letters `T`, the twists `A` of the resolutions, the genuine cups and
caps of the pair words `a^∨ a` of the letters, `K : LoopCaps`), the cup of a string `U` is the nested cups of its
letters, its first letter outermost (`stringCup`), into the bend word `bendWord K U = a^∨ (bendWord K W) a` for
`U = a W`; the pairing of the two parts of that word is the nested caps (`stringCap`). The value of a disc at a station
is the probe row, in the fixed unit vectors of the simple bimodules, of its value at the summand on the right.

* `typedVal_capE`, `typedVal_cupE`: the genuine cap and cup of a letter at a lift are the datum cap and cup of its
  typed pair word beside the identity of `𝒩` (`datumCap`, `datumCup`);
* `capConst`, `cupConst`: **the constants of the pairing and of the cup of a string** at a station; `capConst_cons`,
  `cupConst_cons`: the constants of nested caps and cups multiply, the inner string read at the summand that the
  matching of the outer letter gives; `capConst_eq_prod`, `cupConst_eq_prod`: **they are products of constants from a
  finite list, one for each letter** (`letterCapConst`, `letterCupConst` at the pair word of the letter, the numbers
  of its legs and the summand at which it stands, listed by `bendFactors`);
* `capConst_ne_zero_iff`, `cupConst_ne_zero_iff`: **the constants are not zero** exactly when the two legs of every
  letter carry the same number at a summand where the letter is defined (from the rows of the turns, `CapVecRows`,
  `CupVecRows`, and the transposed lines of the duals);
* `rule3_bend`: **the disc of a bend**, with the empty port, has at every station the value `κ = cupConst …`;
* `rule3_pairing`, `rule3_pairing_all`: **a pairing** of two adjacent parts `Y Y^∨` of the front of `Δ'` multiplies
  the value at every station by `κ' = capConst …`, the station unchanged;
* `rule3_bendFront`: **a wire of the port bent into the front** (`bendFrontE`): the value at the station `c` is
  `κ' = letterCupConst …` times the value of `Δ'` at the station given by the matching of the bent letter, the line
  of the port followed by the line of the bent leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (capRep cupRep idxList readsOn)
open scoped Kronecker

/-! ## The datum caps and cups of a pair word -/

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The datum cap of a word** beside the identity of `𝒩`: the genuine pairing of the coordinates of the two halves. -/
def datumCap (w₀ : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim w₀) L.K :=
  (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Matrix.of fun _ i => capRep (K := L.K) 1 [] (idxList R.letterDim w₀ i)

/-- **The datum cup of a word** beside the identity of `𝒩`. -/
def datumCup (w₀ : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim w₀) (R.Reg × WordIdx R.letterDim []) L.K :=
  (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Matrix.of fun o _ => cupRep (K := L.K) 1 (idxList R.letterDim w₀ o) []

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The constant of the cap of a letter**, from the datum alone: at the pair word `w₀ = [Y^∨, Y]` of its factor,
the numbers of the selected word `s` and the summand `c`, the row of the datum cap from the line of `s` at `(c, c)` to
the unit of `𝒩` there, at the zero indices; zero where the matching of `s` does not return `c`. -/
def letterCapConst (w₀ : List (Fin R.letters)) (s : SelWord R) (c : Fin M.blocks) : L.K :=
  if e : s.letters = w₀ then
    (if h : M.leftOf s c = some c then bendConst ML (datumCap w₀) s [] e rfl c c h rfl else 0) else 0

/-- **The constant of the cup of a letter**, from the datum alone. -/
def letterCupConst (w₀ : List (Fin R.letters)) (s : SelWord R) (c : Fin M.blocks) : L.K :=
  if e : s.letters = w₀ then
    (if h : M.leftOf s c = some c then bendConst ML (datumCup w₀) [] s rfl e c c rfl h else 0) else 0

end Datum

/-! ## The genuine cap and cup of a letter at a lift -/

section Letter

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- The canonical label of the genuine cap of a letter: the list `1`. -/
abbrev capEL (a : Fin n) : Expr.Labels R.Perms readers (K.capE a) :=
  Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)

/-- The canonical label of the genuine cup of a letter: the list `1`. -/
abbrev cupEL (a : Fin n) : Expr.Labels R.Perms readers (K.cupE a) :=
  Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms)

omit K in
theorem idxList_pair (x a : Fin n) (l : H)
    (y : WordIdx R.letterDim (T.word [x, a] l)) :
    idxList R.letterDim (T.word [x, a] l) y = [(T.wordEquiv [x, a] l y).1.val, (T.wordEquiv [x, a] l y).2.1.val] := by
  rw [← T.idxList_wordEquiv]
  rfl

/-- **The genuine cap of a letter at a lift in typed coordinates** is the datum cap of its typed pair word beside the
identity of `𝒩`. -/
theorem typedVal_capE (hA : TwistLaws R A act) (ρ : H) (a : Fin n) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ [K.dual a, a] ρ) ρ (K.capE a) (capEL K a) 1 1 =
      datumCap (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) := by
  have hN := LoopCaps.twistedBy_cast (K.cap_input a) (K.cap_output a) (K.cap_mat a) ρ (K.cap_natural a ρ)
  rw [K.nodeTwist_cap a ρ, hA.one, K.leftLift_pair a ρ] at hN
  have hk := T.conjugate_eq_one_kron laws ρ (leftLift T.σ [] ρ) _ hN
  rw [T.typedVal_one hA]
  have hU : T.unitL laws mat A readers hreaders ρ (K.capE a) (capEL K a) =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ pairCap (L := L) T.dim (K.dual a) a := by
    exact (K.unitL_capE hA ρ a).trans hk
  rw [hU]
  ext ⟨r, u⟩ ⟨r', y⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, datumCap,
    Matrix.kroneckerMap_apply, Matrix.of_apply, pairCap]
  change _ = (1 : Matrix R.Reg R.Reg L.K) r r' * capRep (K := L.K) 1 [] (idxList R.letterDim _ y)
  rw [idxList_pair (K.dual a) a (leftLift T.σ [K.dual a, a] ρ) y]
  congr 1
  simp only [capRep, List.drop, List.take, List.reverse_cons, List.reverse_nil, List.nil_append, true_and,
    List.cons.injEq, and_true]
  exact if_congr eq_comm rfl rfl

/-- **The genuine cup of a letter at a lift in typed coordinates** is the datum cup of its typed pair word beside the
identity of `𝒩`. -/
theorem typedVal_cupE (hA : TwistLaws R A act) (ρ : H) (a : Fin n) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (K.cupE a) (cupEL K a) 1 1 =
      datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) := by
  have hN := LoopCaps.twistedBy_cast (K.cup_input a) (K.cup_output a) (K.cup_mat a) ρ (K.cup_natural a ρ)
  rw [K.nodeTwist_cup a ρ, hA.one, K.leftLift_pair a ρ] at hN
  have hk := T.conjugate_eq_one_kron laws (leftLift T.σ [] ρ) ρ _ hN
  rw [T.typedVal_one hA]
  have hU : T.unitL laws mat A readers hreaders ρ (K.cupE a) (cupEL K a) =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ pairCup (L := L) T.dim (K.dual a) a := by
    exact (K.unitL_cupE hA ρ a).trans hk
  rw [hU]
  ext ⟨r, y⟩ ⟨r', u⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, datumCup,
    Matrix.kroneckerMap_apply, Matrix.of_apply, pairCup]
  change _ = (1 : Matrix R.Reg R.Reg L.K) r r' * cupRep (K := L.K) 1 (idxList R.letterDim _ y) []
  rw [idxList_pair (K.dual a) a (leftLift T.σ [K.dual a, a] ρ) y]
  congr 1
  simp only [cupRep, List.drop, List.take, List.reverse_cons, List.reverse_nil, List.nil_append, true_and,
    List.cons.injEq, and_true]
  exact if_congr eq_comm rfl rfl

end Letter

/-! ## The cups and the pairings of strings -/

section Strings

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}

/-- **The word of the bend of a string** `U`, its first letter outermost: `a^∨ (bendWord W) a` for `U = a W`. -/
def bendWord : List (Fin n) → List (Fin n)
  | [] => []
  | a :: W => K.dual a :: (bendWord W ++ [a])

/-- **The pairing of the two parts of the bend word of a string**: the nested caps of its letters, the inner string
paired first. -/
def stringCap : (U : List (Fin n)) → Expr S (bendWord K U) []
  | [] => Expr.id []
  | a :: W => Expr.comp (v := [K.dual a, a])
      (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCap W) (Expr.id [a])))
      (K.capE a)

/-- **The cup of a string**: the nested cups of its letters, the outer cup first. -/
def stringCup : (U : List (Fin n)) → Expr S [] (bendWord K U)
  | [] => Expr.id []
  | a :: W => Expr.comp (v := [K.dual a, a]) (K.cupE a)
      (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCup W) (Expr.id [a])))

/-- The labels of the pairing of a string: the list `1` at every node. -/
def stringCapL : (U : List (Fin n)) → Expr.Labels R.Perms readers (stringCap K U)
  | [] => (1 : R.Perms)
  | a :: W => ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCapL W, (1 : R.Perms))), capEL K a)

/-- The labels of the cup of a string: the list `1` at every node. -/
def stringCupL : (U : List (Fin n)) → Expr.Labels R.Perms readers (stringCup K U)
  | [] => (1 : R.Perms)
  | a :: W => ((1 : R.Perms), cupEL K a, ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCupL W, (1 : R.Perms))))

/-- The bend word of a string does not change the lift. -/
theorem wordPerm_bendWord : ∀ U : List (Fin n), wordPerm T.σ (bendWord K U) = 1
  | [] => rfl
  | a :: W => by
      have h := wordPerm_bendWord W
      simp only [bendWord, wordPerm_cons, wordPerm_append, h, wordPerm_nil, one_mul, mul_one, K.sigma_dual a]

end Strings

/-! ## Values at the lifts that commute with both actions -/

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- The probe row of a value at the lifts depends on the lift of its input, its list and its twist only through
their values. -/
theorem mrow_typedVal_congr {lin lin' : H} (e : lin = lin') {h h' : R.Perms} (eh : h = h') {s s' : H} (es : s = s')
    (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ D μ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin' ρ D μ h' s') sv ev c := by
  subst e eh es
  rfl

/-- **A value at the lifts with the list `1` at its root and an untwisted node commutes with the left action.** -/
theorem typedVal_twistedBy_one (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)} (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D) (htop : Expr.top D μ = 1) (hnt : nodeTwist T.σ u v ρ = 1) :
    R.TwistedBy laws 1 (T.typedVal laws mat A readers hreaders lin ρ D μ 1 1) := by
  rw [T.typedVal_one hA]
  have h := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ D μ
  rw [htop, hnt, laws.slotAction_one, hA.one, Matrix.one_mul] at h
  exact h.submatrix _ _

/-- **The value of an identity at the lifts** is the identity. -/
theorem typedVal_id (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n)) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ w ρ) ρ (Expr.id (S := S) w) (1 : R.Perms) 1 1 = 1 := by
  rw [T.typedVal_one hA, T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ w 1
    (show (1 : R.Perms) = 1 from rfl)]
  ext ⟨r, x⟩ ⟨r', y⟩
  simp [Matrix.one_apply, Prod.ext_iff]

/-- **The point of a line**: the input index of the line of a selected word of `w` at the blocks `(b, c)`, at the
zero indices of the matrix units. -/
def linePt (w : List (Fin R.letters)) (s : SelWord R) (e : s.letters = w) (b c : Fin M.blocks)
    (h : M.leftOf s c = some b) : Σ u : List (Fin R.letters), M.BasisIdx u :=
  ⟨w, ⟨⟨s, e⟩, b, c, M.lineIdx s b c h, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩⟩

omit ML in
theorem linePt_congr {w w' : List (Fin R.letters)} (hw : w = w') (s : SelWord R) (e : s.letters = w)
    (e' : s.letters = w') (b c : Fin M.blocks) (h : M.leftOf s c = some b) :
    linePt (hsize := hsize) w s e b c h = linePt (hsize := hsize) w' s e' b c h := by
  subst hw
  rfl

omit ML in
theorem linePt_sel_congr {w : List (Fin R.letters)} {s s' : SelWord R} (hs : s = s') (e : s.letters = w)
    (e' : s'.letters = w) (b c : Fin M.blocks) (h : M.leftOf s c = some b) (h' : M.leftOf s' c = some b) :
    linePt (hsize := hsize) w s e b c h = linePt (hsize := hsize) w s' e' b c h' := by
  subst hs
  rfl

omit ML in
/-- The point of the line of a concatenation of words of line letters is the basis index of the pair of points. -/
theorem linePt_append {w₁ w₂ : List (Fin R.letters)} (s₁ s₂ : SelWord R) (e₁ : s₁.letters = w₁)
    (e₂ : s₂.letters = w₂) (e : (s₁ ++ s₂).letters = w₁ ++ w₂) (hl₁ : ∀ x ∈ s₁, M.isLine x.1)
    (hl₂ : ∀ x ∈ s₂, M.isLine x.1) (b c₁ c : Fin M.blocks) (h : M.leftOf (s₁ ++ s₂) c = some b)
    (h₁ : M.leftOf s₁ c₁ = some b) (h₂ : M.leftOf s₂ c = some c₁) :
    linePt (hsize := hsize) (w₁ ++ w₂) (s₁ ++ s₂) e b c h =
      ⟨w₁ ++ w₂, M.basisOfPair ⟨⟨s₁, e₁⟩, ⟨s₂, e₂⟩, b, c₁, c, M.lineIdx s₁ b c₁ h₁, M.lineIdx s₂ c₁ c h₂,
        ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩⟩ := by
  unfold linePt MoritaLines.basisOfPair
  rw [M.lineIdx_append s₁ s₂ hl₁ hl₂ b c₁ c h h₁ h₂]
  rfl

/-- **The constant of a bend is the probe row at the point of the line.** -/
theorem bendConst_eq_mrow {v' v : List (Fin R.letters)}
    (Q : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v') L.K) (sv' sv : SelWord R)
    (ev' : sv'.letters = v') (ev : sv.letters = v) (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b)
    (hb : M.leftOf sv c = some b) :
    bendConst ML Q sv' sv ev' ev b c hb' hb =
      ML.mrow Q sv ev c (linePt (hsize := hsize) v' sv' ev' b c hb') ⟨b, ⟨0, hsize b⟩⟩ ⟨c, ⟨0, hsize c⟩⟩ := by
  unfold linePt
  rw [ML.mrow_mk]
  simp only [↓reduceIte, hb, ↓reduceDIte]
  rfl

omit ML in
/-- The letters of a selected word with the letters of a selected word of line letters are lines. -/
theorem lines_of_letters {s s' : SelWord R} (h : s.letters = s'.letters) (hl : ∀ x ∈ s', M.isLine x.1) :
    ∀ x ∈ s, M.isLine x.1 := by
  intro x hx
  have hm : x.1 ∈ s'.letters := by rw [← h]; exact List.mem_map_of_mem hx
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
  rw [← hyx]
  exact hl y hy

omit ML in
/-- The input index of a line at the zero indices is the point of the line of any equal selected word. -/
theorem pt_eq_linePt {w : List (Fin R.letters)} (s : SelOver R w) (hl : ∀ x ∈ s.1, M.isLine x.1) (b c : Fin M.blocks)
    (ι : M.MIdx s.1 b c) (s' : SelWord R) (hs : s.1 = s') (e' : s'.letters = w) (h : M.leftOf s' c = some b) :
    (⟨w, ⟨s, b, c, ι, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩⟩ : Σ u : List (Fin R.letters), M.BasisIdx u) =
      linePt (hsize := hsize) w s' e' b c h := by
  obtain ⟨s₀, e₀⟩ := s
  simp only at hs hl ι ⊢
  subst hs
  have := M.midx_subsingleton s₀ hl b c
  rw [Subsingleton.elim ι (M.lineIdx s₀ b c h)]
  rfl

/-- **The pairing or the cup between identities, at the zero indices** (Rule 3): the probe row of
`1_{L₀} ⊗ g ⊗ 1_{R₀}` at the station `c`, from the line of `s₁ (sg) s₃` to the line of `s₁ (sg') s₃`, is that of `g`
at the summand `c₂` that the matching of `s₃` gives, from the line of `sg` to the line of `sg'`. -/
theorem mrow_idTensor_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {L₀ R₀ u w : List (Fin n)}
    (g : Expr S u w) (ℓg : Expr.Labels R.Perms readers g)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id L₀) (Expr.tensor g (Expr.id R₀)))
      ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓg, (1 : R.Perms))))
    (hut : wordPerm T.σ u = wordPerm T.σ w)
    (s₁ sg sg' s₃ : SelWord R) (e₁ : s₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ)))
    (eg : sg.letters = T.word u (leftLift T.σ u (leftLift T.σ R₀ ρ)))
    (eg' : sg'.letters = T.word w (leftLift T.σ w (leftLift T.σ R₀ ρ)))
    (e₃ : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ))
    (ein : (s₁ ++ (sg ++ s₃)).letters = T.word (L₀ ++ (u ++ R₀)) (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ))
    (eout : (s₁ ++ (sg' ++ s₃)).letters = T.word (L₀ ++ (w ++ R₀)) (leftLift T.σ (L₀ ++ (w ++ R₀)) ρ))
    (hl₁ : ∀ x ∈ s₁, M.isLine x.1) (hlg : ∀ x ∈ sg, M.isLine x.1) (hlg' : ∀ x ∈ sg', M.isLine x.1)
    (hl₃ : ∀ x ∈ s₃, M.isLine x.1) (b b₂ c₂ c : Fin M.blocks) (hc₂ : M.leftOf s₃ c = some c₂)
    (hb₂ : M.leftOf sg c₂ = some b₂) (hb₂' : M.leftOf sg' c₂ = some b₂) (hb : M.leftOf s₁ b₂ = some b)
    (hin : M.leftOf (s₁ ++ (sg ++ s₃)) c = some b) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ) ρ
        (Expr.tensor (Expr.id L₀) (Expr.tensor g (Expr.id R₀)))
        ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓg, (1 : R.Perms))) 1 1) (s₁ ++ (sg' ++ s₃)) eout c
        (linePt (hsize := hsize) _ (s₁ ++ (sg ++ s₃)) ein b c hin) ⟨b, ⟨0, hsize b⟩⟩ ⟨c, ⟨0, hsize c⟩⟩ =
      ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ R₀ ρ)) (leftLift T.σ R₀ ρ) g ℓg
          1 1) sg' eg' c₂ (linePt (hsize := hsize) _ sg eg b₂ c₂ hb₂) ⟨b₂, ⟨0, hsize b₂⟩⟩ ⟨c₂, ⟨0, hsize c₂⟩⟩ := by
  have hlift : leftLift T.σ (u ++ R₀) ρ = leftLift T.σ (w ++ R₀) ρ := by
    simp only [leftLift, wordPerm_append, hut]
  have hnt : nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ = 1 := by
    simp only [nodeTwist, hlift, inv_mul_cancel]
  have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  -- the selected words of the parts of the input at the lifts of the tensor rule
  have e₁in : s₁.letters = T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) := by
    rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]; exact e₁
  have e₂out : (sg' ++ s₃).letters = T.word (w ++ R₀) (leftLift T.σ (w ++ R₀) ρ) := by
    rw [SelWord.letters_append, eg', e₃, T.word_tensorOut]
  have e₂in : (sg ++ s₃).letters = T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1) := by
    rw [mul_one, SelWord.letters_append, eg, e₃, T.word_tensorOut]
  have egin : sg.letters = T.word u (leftLift T.σ (u ++ R₀) ρ * 1) := by
    rw [mul_one, leftLift_append T.σ u R₀]; exact eg
  have e₃in : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ * 1) := by rw [mul_one]; exact e₃
  have hl₂ : ∀ x ∈ sg' ++ s₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hlg' x) (hl₃ x)
  have hl₂in : ∀ x ∈ sg ++ s₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hlg x) (hl₃ x)
  have hc₁ : M.leftOf (sg' ++ s₃) c = some b₂ := by rw [MoritaLines.leftOf_append, hc₂]; exact hb₂'
  have h₂ : M.leftOf (sg ++ s₃) c = some b₂ := by rw [MoritaLines.leftOf_append, hc₂]; exact hb₂
  -- the outer tensor product
  rw [mrow_typedVal_congr ML (mul_one (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ)).symm rfl rfl,
    T.mrow_typedVal_tensor ML hA hT ρ (Expr.id L₀) (Expr.tensor g (Expr.id R₀)) _ hc 1 1 s₁ (sg' ++ s₃) e₁ e₂out
      hl₁ hl₂ eout c b₂ hc₁]
  have hpt : linePt (hsize := hsize) _ (s₁ ++ (sg ++ s₃)) ein b c hin =
      ⟨T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) ++ T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1),
        M.basisOfPair ⟨⟨s₁, e₁in⟩, ⟨sg ++ s₃, e₂in⟩, b, b₂, c, M.lineIdx s₁ b b₂ hb, M.lineIdx (sg ++ s₃) b₂ c h₂,
          ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩⟩ := by
    rw [linePt_congr (show T.word (L₀ ++ (u ++ R₀)) (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ) =
      T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) ++ T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1) by
      rw [← T.word_tensorIn, mul_one]) _ ein (by rw [SelWord.letters_append, e₁in, e₂in]) b c hin]
    exact linePt_append _ _ e₁in e₂in _ hl₁ hl₂in b b₂ c hin hb h₂
  rw [hpt]
  have hX₁ : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1)
      (leftLift T.σ (w ++ R₀) ρ) (Expr.id (S := S) L₀) (1 : R.Perms)
      (Expr.top (Expr.tensor g (Expr.id R₀)) ((1 : R.Perms), ℓg, (1 : R.Perms)) *
        act (nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ) 1) (nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ * 1)) s₁ e₁ b₂ =
      ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1)))
        (R.Reg × WordIdx R.letterDim (T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1))) L.K) s₁ e₁in b₂ := by
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ))
      (by rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]) (h' := 1) (by rw [hact, mul_one]; rfl) (s' := 1)
      (by rw [hnt, mul_one]), typedVal_id hA]
    exact mrow_one_congr ML (by rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]) s₁ e₁ e₁in b₂
  rw [hX₁, tensP_one_left ML s₁ e₁in b₂ _ ⟨sg ++ s₃, e₂in⟩ b c hb]
  -- the inner tensor product
  rw [T.mrow_typedVal_tensor ML hA hT ρ g (Expr.id R₀) _ hc.2.1 1 1 sg' s₃ eg' e₃ hlg' hl₃ e₂out c c₂ hc₂]
  have hpt₂ : (⟨T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1), ⟨⟨sg ++ s₃, e₂in⟩, b₂, c, M.lineIdx (sg ++ s₃) b₂ c h₂,
      ⟨0, hsize b₂⟩, ⟨0, hsize c⟩⟩⟩ : Σ w : List (Fin R.letters), M.BasisIdx w) =
      ⟨T.word u (leftLift T.σ (u ++ R₀) ρ * 1) ++ T.word R₀ (leftLift T.σ R₀ ρ * 1),
        M.basisOfPair ⟨⟨sg, egin⟩, ⟨s₃, e₃in⟩, b₂, c₂, c, M.lineIdx sg b₂ c₂ hb₂, M.lineIdx s₃ c₂ c hc₂,
          ⟨0, hsize b₂⟩, ⟨0, hsize c⟩⟩⟩ := by
    refine (linePt_congr (hsize := hsize) (T.word_tensorIn u R₀ ρ 1) _ e₂in
      (by rw [SelWord.letters_append, egin, e₃in]) b₂ c h₂).trans ?_
    exact linePt_append _ _ egin e₃in _ hlg hl₃ b₂ c₂ c h₂ hb₂ hc₂
  rw [hpt₂]
  have hX₂ : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ R₀ ρ * 1) ρ (Expr.id (S := S) R₀)
      (1 : R.Perms) 1 1) s₃ e₃ c =
      ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word R₀ (leftLift T.σ R₀ ρ * 1)))
        (R.Reg × WordIdx R.letterDim (T.word R₀ (leftLift T.σ R₀ ρ * 1))) L.K) s₃ e₃in c := by
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ R₀ ρ) (mul_one _) rfl rfl, typedVal_id hA]
    exact mrow_one_congr ML (by rw [mul_one]) s₃ e₃ e₃in c
  rw [hX₂, tensP_one_right ML _ s₃ e₃in c₂ c ⟨sg, egin⟩ b₂ hc₂]
  rw [mrow_typedVal_congr ML (lin' := leftLift T.σ u (leftLift T.σ R₀ ρ)) (by rw [mul_one, leftLift_append T.σ u R₀])
    (h' := 1) (by rw [hact, mul_one]; rfl) (s' := 1) (by rw [nodeTwist_self, mul_one])]
  exact congrArg (fun P => ML.mrow _ sg' eg' c₂ P ⟨b₂, ⟨0, hsize b₂⟩⟩ ⟨c₂, ⟨0, hsize c₂⟩⟩)
    (linePt_congr (hsize := hsize) (by rw [mul_one, leftLift_append T.σ u R₀]) sg egin eg b₂ c₂ hb₂)

/-- **The identities keep the numbers of their letters** (Rule 3): the probe row of `1_{L₀} ⊗ g ⊗ 1_{R₀}` at the zero
indices vanishes from the line of `s₁ (sg) s₃` into a selected word `t₁ (sg') t₃` with other numbers on the
identities. -/
theorem mrow_idTensor_zero_off (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {L₀ R₀ u w : List (Fin n)} (g : Expr S u w) (ℓg : Expr.Labels R.Perms readers g)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id L₀) (Expr.tensor g (Expr.id R₀)))
      ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓg, (1 : R.Perms))))
    (hut : wordPerm T.σ u = wordPerm T.σ w)
    (s₁ sg s₃ t₁ sg' t₃ : SelWord R) (e₁ : s₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ)))
    (eg : sg.letters = T.word u (leftLift T.σ u (leftLift T.σ R₀ ρ)))
    (e₃ : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ))
    (f₁ : t₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ)))
    (eg' : sg'.letters = T.word w (leftLift T.σ w (leftLift T.σ R₀ ρ)))
    (f₃ : t₃.letters = T.word R₀ (leftLift T.σ R₀ ρ))
    (ein : (s₁ ++ (sg ++ s₃)).letters = T.word (L₀ ++ (u ++ R₀)) (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ))
    (eout : (t₁ ++ (sg' ++ t₃)).letters = T.word (L₀ ++ (w ++ R₀)) (leftLift T.σ (L₀ ++ (w ++ R₀)) ρ))
    (hl₁ : ∀ x ∈ s₁, M.isLine x.1) (hlg : ∀ x ∈ sg, M.isLine x.1) (hl₃ : ∀ x ∈ s₃, M.isLine x.1)
    (hm₁ : ∀ x ∈ t₁, M.isLine x.1) (hlg' : ∀ x ∈ sg', M.isLine x.1) (hm₃ : ∀ x ∈ t₃, M.isLine x.1)
    (hne : t₁ ≠ s₁ ∨ t₃ ≠ s₃) (b b₂ c₂ c : Fin M.blocks) (hc₂ : M.leftOf s₃ c = some c₂)
    (hb₂ : M.leftOf sg c₂ = some b₂) (hb : M.leftOf s₁ b₂ = some b)
    (hin : M.leftOf (s₁ ++ (sg ++ s₃)) c = some b) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ) ρ
        (Expr.tensor (Expr.id L₀) (Expr.tensor g (Expr.id R₀)))
        ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓg, (1 : R.Perms))) 1 1) (t₁ ++ (sg' ++ t₃)) eout c
        (linePt (hsize := hsize) _ (s₁ ++ (sg ++ s₃)) ein b c hin) ⟨b, ⟨0, hsize b⟩⟩ ⟨c, ⟨0, hsize c⟩⟩ = 0 := by
  have hlift : leftLift T.σ (u ++ R₀) ρ = leftLift T.σ (w ++ R₀) ρ := by
    simp only [leftLift, wordPerm_append, hut]
  have hnt : nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ = 1 := by
    simp only [nodeTwist, hlift, inv_mul_cancel]
  have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  have e₁in : s₁.letters = T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) := by
    rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]; exact e₁
  have f₁in : t₁.letters = T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) := by
    rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]; exact f₁
  have f₂out : (sg' ++ t₃).letters = T.word (w ++ R₀) (leftLift T.σ (w ++ R₀) ρ) := by
    rw [SelWord.letters_append, eg', f₃, T.word_tensorOut]
  have e₂in : (sg ++ s₃).letters = T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1) := by
    rw [mul_one, SelWord.letters_append, eg, e₃, T.word_tensorOut]
  have egin : sg.letters = T.word u (leftLift T.σ (u ++ R₀) ρ * 1) := by
    rw [mul_one, leftLift_append T.σ u R₀]; exact eg
  have e₃in : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ * 1) := by rw [mul_one]; exact e₃
  have f₃in : t₃.letters = T.word R₀ (leftLift T.σ R₀ ρ * 1) := by rw [mul_one]; exact f₃
  have hm₂ : ∀ x ∈ sg' ++ t₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hlg' x) (hm₃ x)
  have hl₂in : ∀ x ∈ sg ++ s₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hlg x) (hl₃ x)
  have h₂ : M.leftOf (sg ++ s₃) c = some b₂ := by rw [MoritaLines.leftOf_append, hc₂]; exact hb₂
  rcases hc₁ : M.leftOf (sg' ++ t₃) c with _ | c₁
  · have h0 : M.leftOf (t₁ ++ (sg' ++ t₃)) c = none := by rw [MoritaLines.leftOf_append, hc₁]; rfl
    rw [ML.mrow_eq_zero_of_leftOf _ _ _ c h0]
    rfl
  rw [mrow_typedVal_congr ML (mul_one (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ)).symm rfl rfl,
    T.mrow_typedVal_tensor ML hA hT ρ (Expr.id L₀) (Expr.tensor g (Expr.id R₀)) _ hc 1 1 t₁ (sg' ++ t₃) f₁ f₂out
      hm₁ hm₂ eout c c₁ hc₁]
  have hpt : linePt (hsize := hsize) _ (s₁ ++ (sg ++ s₃)) ein b c hin =
      ⟨T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) ++ T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1),
        M.basisOfPair ⟨⟨s₁, e₁in⟩, ⟨sg ++ s₃, e₂in⟩, b, b₂, c, M.lineIdx s₁ b b₂ hb, M.lineIdx (sg ++ s₃) b₂ c h₂,
          ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩⟩ := by
    rw [linePt_congr (show T.word (L₀ ++ (u ++ R₀)) (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ) =
      T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) ++ T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1) by
      rw [← T.word_tensorIn, mul_one]) _ ein (by rw [SelWord.letters_append, e₁in, e₂in]) b c hin]
    exact linePt_append _ _ e₁in e₂in _ hl₁ hl₂in b b₂ c hin hb h₂
  rw [hpt]
  have hX₁ : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1)
      (leftLift T.σ (w ++ R₀) ρ) (Expr.id (S := S) L₀) (1 : R.Perms)
      (Expr.top (Expr.tensor g (Expr.id R₀)) ((1 : R.Perms), ℓg, (1 : R.Perms)) *
        act (nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ) 1) (nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ * 1)) t₁ f₁ c₁ =
      ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1)))
        (R.Reg × WordIdx R.letterDim (T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1))) L.K) t₁ f₁in c₁ := by
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ))
      (by rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]) (h' := 1) (by rw [hact, mul_one]; rfl) (s' := 1)
      (by rw [hnt, mul_one]), typedVal_id hA]
    exact mrow_one_congr ML (by rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]) t₁ f₁ f₁in c₁
  rw [hX₁]
  rcases hne with h1 | h3
  · refine tensP_one_left_off ML t₁ f₁in c₁ _ _ ?_ _ _
    intro h
    exact h1 (congrArg Subtype.val h).symm
  rw [MultLines.tensP_pair (hsize := hsize)]
  refine Finset.sum_eq_zero fun m _ => ?_
  refine mul_eq_zero_of_right _ ?_
  unfold MoritaLines.pairRight
  simp only
  rcases hc₂' : M.leftOf t₃ c with _ | c₂'
  · have h0 : M.leftOf (sg' ++ t₃) c = none := by rw [MoritaLines.leftOf_append, hc₂']; rfl
    rw [ML.mrow_eq_zero_of_leftOf _ _ _ c h0]
    rfl
  rw [T.mrow_typedVal_tensor ML hA hT ρ g (Expr.id R₀) _ hc.2.1 1 1 sg' t₃ eg' f₃ hlg' hm₃ f₂out c c₂' hc₂']
  have hpt₂ : (⟨T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1), ⟨⟨sg ++ s₃, e₂in⟩, b₂, c, M.lineIdx (sg ++ s₃) b₂ c h₂,
      ⟨0, hsize b₂⟩, ⟨0, hsize c⟩⟩⟩ : Σ w : List (Fin R.letters), M.BasisIdx w) =
      ⟨T.word u (leftLift T.σ (u ++ R₀) ρ * 1) ++ T.word R₀ (leftLift T.σ R₀ ρ * 1),
        M.basisOfPair ⟨⟨sg, egin⟩, ⟨s₃, e₃in⟩, b₂, c₂, c, M.lineIdx sg b₂ c₂ hb₂, M.lineIdx s₃ c₂ c hc₂,
          ⟨0, hsize b₂⟩, ⟨0, hsize c⟩⟩⟩ := by
    refine (linePt_congr (hsize := hsize) (T.word_tensorIn u R₀ ρ 1) _ e₂in
      (by rw [SelWord.letters_append, egin, e₃in]) b₂ c h₂).trans ?_
    exact linePt_append _ _ egin e₃in _ hlg hl₃ b₂ c₂ c h₂ hb₂ hc₂
  rw [hpt₂]
  have hX₂ : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ R₀ ρ * 1) ρ (Expr.id (S := S) R₀)
      (1 : R.Perms) 1 1) t₃ f₃ c =
      ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word R₀ (leftLift T.σ R₀ ρ * 1)))
        (R.Reg × WordIdx R.letterDim (T.word R₀ (leftLift T.σ R₀ ρ * 1))) L.K) t₃ f₃in c := by
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ R₀ ρ) (mul_one _) rfl rfl, typedVal_id hA]
    exact mrow_one_congr ML (by rw [mul_one]) t₃ f₃ f₃in c
  rw [hX₂]
  refine tensP_one_right_off ML _ t₃ f₃in c₂' c _ ?_ _ _
  intro h
  exact h3 (congrArg Subtype.val h).symm

/-- The probe row of `1_{L₀} ⊗ g ⊗ 1_{R₀}` at the zero indices vanishes from the line of `s₁ (sg) s₃` into the line
of `s₁ (sg') s₃` when the matching of `sg' s₃` does not carry the station to the block between `s₁` and `sg`. -/
theorem mrow_idTensor_zero_offMid (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {L₀ R₀ u w : List (Fin n)} (g : Expr S u w) (ℓg : Expr.Labels R.Perms readers g)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id L₀) (Expr.tensor g (Expr.id R₀)))
      ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓg, (1 : R.Perms))))
    (hut : wordPerm T.σ u = wordPerm T.σ w)
    (s₁ sg sg' s₃ : SelWord R) (e₁ : s₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ)))
    (eg : sg.letters = T.word u (leftLift T.σ u (leftLift T.σ R₀ ρ)))
    (eg' : sg'.letters = T.word w (leftLift T.σ w (leftLift T.σ R₀ ρ)))
    (e₃ : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ))
    (ein : (s₁ ++ (sg ++ s₃)).letters = T.word (L₀ ++ (u ++ R₀)) (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ))
    (eout : (s₁ ++ (sg' ++ s₃)).letters = T.word (L₀ ++ (w ++ R₀)) (leftLift T.σ (L₀ ++ (w ++ R₀)) ρ))
    (hl₁ : ∀ x ∈ s₁, M.isLine x.1) (hlg : ∀ x ∈ sg, M.isLine x.1) (hlg' : ∀ x ∈ sg', M.isLine x.1)
    (hl₃ : ∀ x ∈ s₃, M.isLine x.1) (b b₂ c₂ c : Fin M.blocks) (hc₂ : M.leftOf s₃ c = some c₂)
    (hb₂ : M.leftOf sg c₂ = some b₂) (hb₂' : M.leftOf sg' c₂ ≠ some b₂) (hb : M.leftOf s₁ b₂ = some b)
    (hin : M.leftOf (s₁ ++ (sg ++ s₃)) c = some b) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ) ρ
        (Expr.tensor (Expr.id L₀) (Expr.tensor g (Expr.id R₀)))
        ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓg, (1 : R.Perms))) 1 1) (s₁ ++ (sg' ++ s₃)) eout c
        (linePt (hsize := hsize) _ (s₁ ++ (sg ++ s₃)) ein b c hin) ⟨b, ⟨0, hsize b⟩⟩ ⟨c, ⟨0, hsize c⟩⟩ = 0 := by
  have hlift : leftLift T.σ (u ++ R₀) ρ = leftLift T.σ (w ++ R₀) ρ := by
    simp only [leftLift, wordPerm_append, hut]
  have hnt : nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ = 1 := by
    simp only [nodeTwist, hlift, inv_mul_cancel]
  have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  have e₁in : s₁.letters = T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) := by
    rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]; exact e₁
  have e₂out : (sg' ++ s₃).letters = T.word (w ++ R₀) (leftLift T.σ (w ++ R₀) ρ) := by
    rw [SelWord.letters_append, eg', e₃, T.word_tensorOut]
  have e₂in : (sg ++ s₃).letters = T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1) := by
    rw [mul_one, SelWord.letters_append, eg, e₃, T.word_tensorOut]
  have hl₂ : ∀ x ∈ sg' ++ s₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hlg' x) (hl₃ x)
  have hl₂in : ∀ x ∈ sg ++ s₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hlg x) (hl₃ x)
  have h₂ : M.leftOf (sg ++ s₃) c = some b₂ := by rw [MoritaLines.leftOf_append, hc₂]; exact hb₂
  rcases hc₁ : M.leftOf (sg' ++ s₃) c with _ | c₁
  · have h0 : M.leftOf (s₁ ++ (sg' ++ s₃)) c = none := by rw [MoritaLines.leftOf_append, hc₁]; rfl
    rw [ML.mrow_eq_zero_of_leftOf _ _ _ c h0]
    rfl
  have hne : b₂ ≠ c₁ := by
    intro h
    apply hb₂'
    rw [MoritaLines.leftOf_append, hc₂] at hc₁
    rw [h]; exact hc₁
  rw [mrow_typedVal_congr ML (mul_one (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ)).symm rfl rfl,
    T.mrow_typedVal_tensor ML hA hT ρ (Expr.id L₀) (Expr.tensor g (Expr.id R₀)) _ hc 1 1 s₁ (sg' ++ s₃) e₁ e₂out
      hl₁ hl₂ eout c c₁ hc₁]
  have hpt : linePt (hsize := hsize) _ (s₁ ++ (sg ++ s₃)) ein b c hin =
      ⟨T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) ++ T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1),
        M.basisOfPair ⟨⟨s₁, e₁in⟩, ⟨sg ++ s₃, e₂in⟩, b, b₂, c, M.lineIdx s₁ b b₂ hb, M.lineIdx (sg ++ s₃) b₂ c h₂,
          ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩⟩ := by
    rw [linePt_congr (show T.word (L₀ ++ (u ++ R₀)) (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ) =
      T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1) ++ T.word (u ++ R₀) (leftLift T.σ (u ++ R₀) ρ * 1) by
      rw [← T.word_tensorIn, mul_one]) _ ein (by rw [SelWord.letters_append, e₁in, e₂in]) b c hin]
    exact linePt_append _ _ e₁in e₂in _ hl₁ hl₂in b b₂ c hin hb h₂
  rw [hpt]
  have hX₁ : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1)
      (leftLift T.σ (w ++ R₀) ρ) (Expr.id (S := S) L₀) (1 : R.Perms)
      (Expr.top (Expr.tensor g (Expr.id R₀)) ((1 : R.Perms), ℓg, (1 : R.Perms)) *
        act (nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ) 1) (nodeTwist T.σ (u ++ R₀) (w ++ R₀) ρ * 1)) s₁ e₁ c₁ =
      ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1)))
        (R.Reg × WordIdx R.letterDim (T.word L₀ (leftLift T.σ (L₀ ++ (u ++ R₀)) ρ * 1))) L.K) s₁ e₁in c₁ := by
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ L₀ (leftLift T.σ (w ++ R₀) ρ))
      (by rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]) (h' := 1) (by rw [hact, mul_one]; rfl) (s' := 1)
      (by rw [hnt, mul_one]), typedVal_id hA]
    exact mrow_one_congr ML (by rw [mul_one, leftLift_append T.σ L₀ (u ++ R₀), hlift]) s₁ e₁ e₁in c₁
  rw [hX₁]
  exact tensP_one_left_offMid ML s₁ e₁in c₁ _ _ hne _ _

omit ML in
/-- The selection at positions depends on the positions of the letters of the word only. -/
theorem selAt_congr_agree : ∀ (u : List (Fin R.letters)) {p q : ℕ → ℕ}, R.Agree u p q →
    R.selAt laws u p = R.selAt laws u q
  | [], _, _, _ => rfl
  | a :: u, p, q, h => by
      simp only [RecordDatum.selAt]
      rw [h 0 (by simp), selAt_congr_agree u (p := fun k => p (k + 1)) (q := fun k => q (k + 1))
        (fun k hk => h (k + 1) (by simp; omega))]

omit ML in
/-- **A layer of readers at the lifts in typed coordinates is the selection of the typed word at its slots.** -/
theorem typedVal_readsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (v : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) v))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn v) ℓ) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ v ρ) ρ (readsOn v) ℓ 1 1 =
      R.selAt laws (T.word v (leftLift T.σ v ρ)) (LiftedLetters.readsPosL readers v ℓ) := by
  rw [T.typedVal_one hA, T.unitL_readsOn readers hreaders hA hT ρ v ℓ hc]
  ext ⟨r, x⟩ ⟨r', y⟩
  simp [LiftedLetters.selAtL, Matrix.submatrix_apply]

/-- A term read on an equal port word. -/
def castIn {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) : Expr S u' v := h ▸ e

/-- The labels of a term read on an equal port word. -/
def castInL {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Expr.Labels R.Perms readers (castIn h e) := by
  subst h
  exact ℓ

omit ML in
theorem lcn_castIn {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (ρ : H) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (castIn h e) (castInL h e ℓ) ↔
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ := by
  subst h
  rfl

/-- The probe row of a term read on an equal port word is that of the term. -/
theorem mrow_typedVal_castIn {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (lin ρ : H) (h₀ : R.Perms) (s₀ : H) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (castIn h e) (castInL h e ℓ) h₀ s₀) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e ℓ h₀ s₀) sv ev c := by
  subst h
  rfl

omit ML in
/-- The value of an identity at lifts with equal input and output lifts and the list `1` is the identity. -/
theorem typedVal_id_heq (hA : TwistLaws R A act) (w : List (Fin n)) (ρ' lin : H) (hl : lin = leftLift T.σ w ρ')
    (h₀ : R.Perms) (hh : h₀ = 1) (s₀ : H) (hs : s₀ = 1) :
    HEq (T.typedVal laws mat A readers hreaders lin ρ' (Expr.id (S := S) w) (1 : R.Perms) h₀ s₀)
      (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word w lin)) (R.Reg × WordIdx R.letterDim (T.word w lin)) L.K) := by
  subst hl hh hs
  rw [typedVal_id hA]

end Lifted

/-! ## The constants of nested caps -/

section Caps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}

omit ML in
/-- The genuine cap of a letter is consistent at its label `1`. -/
theorem lcn_capE (ρ : H) (a : Fin n) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.capE a) (capEL K a) := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cap a) = u) (hv : S.output (K.cap a) = v),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.couponCast (K.cap a) hu hv)
        (Expr.couponCastLabel (readers := readers) (K.cap a) hu hv (1 : R.Perms)) := by
    intro u v hu hv
    subst hu hv
    exact fun _ => rfl
  exact key _ _

omit ML in
/-- The genuine cup of a letter is consistent at its label `1`. -/
theorem lcn_cupE (ρ : H) (a : Fin n) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.cupE a) (cupEL K a) := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cup a) = u) (hv : S.output (K.cup a) = v),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.couponCast (K.cup a) hu hv)
        (Expr.couponCastLabel (readers := readers) (K.cup a) hu hv (1 : R.Perms)) := by
    intro u v hu hv
    subst hu hv
    exact fun _ => rfl
  exact key _ _

omit ML in
theorem top_stringCapL : ∀ U : List (Fin n), Expr.top (stringCap K U) (stringCapL (readers := readers) K U) = 1
  | [] => rfl
  | _ :: _ => rfl

omit ML in
theorem top_stringCupL : ∀ U : List (Fin n), Expr.top (stringCup K U) (stringCupL (readers := readers) K U) = 1
  | [] => rfl
  | _ :: _ => rfl

omit ML in
/-- **The pairing of a string is consistent at its labels.** -/
theorem lcn_stringCap (hA : TwistLaws R A act) : ∀ (U : List (Fin n)) (ρ : H),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (stringCap K U) (stringCapL K U)
  | [], _ => rfl
  | a :: W, ρ => by
      have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
      refine ⟨⟨rfl, ⟨lcn_stringCap hA W _, rfl, ?_⟩, ?_⟩, lcn_capE K ρ a, ?_⟩
      · change (1 : R.Perms) = Expr.top (stringCap K W) (stringCapL K W) * act _ 1
        rw [top_stringCapL, hact, mul_one]
      · change (1 : R.Perms) = 1 * act _ 1
        rw [hact, mul_one]
      · change (1 : R.Perms) = Expr.top (K.capE a) (capEL K a) * act _ 1
        rw [show Expr.top (K.capE a) (capEL (readers := readers) K a) = 1 from Expr.top_couponCastLabel _ _ _ _, hact,
          mul_one]

omit ML in
/-- **The cup of a string is consistent at its labels.** -/
theorem lcn_stringCup (hA : TwistLaws R A act) : ∀ (U : List (Fin n)) (ρ : H),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (stringCup K U) (stringCupL K U)
  | [], _ => rfl
  | a :: W, ρ => by
      have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
      refine ⟨lcn_cupE K ρ a, ⟨rfl, ⟨lcn_stringCup hA W _, rfl, ?_⟩, ?_⟩, ?_⟩
      · change (1 : R.Perms) = Expr.top (stringCup K W) (stringCupL K W) * act _ 1
        rw [top_stringCupL, hact, mul_one]
      · change (1 : R.Perms) = 1 * act _ 1
        rw [hact, mul_one]
      · change (1 : R.Perms) = 1 * act _ (Expr.top (K.cupE a) (cupEL K a))
        rw [show Expr.top (K.cupE a) (cupEL (readers := readers) K a) = 1 from Expr.top_couponCastLabel _ _ _ _, hact,
          mul_one]

/-- **The constant of the pairing of a string** at the right lift `ρ`, the numbers `sv` of the letters of its bend
word and the station `c`: the row of its value from the line of `sv` at `(c, c)` to the unit of `𝒩` there, at the
zero indices; zero where the matching of `sv` does not return `c`. -/
def capConst (ρ : H) (U : List (Fin n)) (sv : SelWord R) (c : Fin M.blocks) : L.K :=
  if e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ) then
    (if h : M.leftOf sv c = some c then
      bendConst ML (T.typedVal laws mat A readers hreaders (leftLift T.σ (bendWord K U) ρ) ρ (stringCap K U)
        (stringCapL K U) 1 1) sv [] e rfl c c h rfl else 0) else 0

/-- **The constants of nested caps multiply** (Rule 3): the constant of the pairing of `a W` at the station `c` is the
constant of the cap of the letter `a` at `c`, at the numbers of its two legs, times the constant of the pairing of
`W` at the summand `c₂` that the matching of the right leg gives, at the lift past that leg. -/
theorem capConst_cons (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (W : List (Fin n)) (t₁ sW t₃ : SelWord R)
    (e₁ : t₁.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)))
    (eW : sW.letters = T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ)))
    (e₃ : t₃.letters = T.word [a] (leftLift T.σ [a] ρ)) (hl₁ : ∀ x ∈ t₁, M.isLine x.1)
    (hlW : ∀ x ∈ sW, M.isLine x.1) (hl₃ : ∀ x ∈ t₃, M.isLine x.1) (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf t₃ c = some c₂) :
    capConst ML K hreaders ρ (a :: W) (t₁ ++ (sW ++ t₃)) c =
      letterCapConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) (t₁ ++ t₃) c *
        capConst ML K hreaders (leftLift T.σ [a] ρ) W sW c₂ := by
  have hpw := wordPerm_bendWord (T := T) K W
  have hBl : leftLift T.σ (bendWord K W ++ [a]) ρ = leftLift T.σ [a] ρ := by
    rw [leftLift_append]; simp only [leftLift, hpw, inv_one, one_mul]
  have e₁' : t₁.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ ([] ++ [a]) ρ)) := e₁
  have e₁in : t₁.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ (bendWord K W ++ [a]) ρ)) := by
    rw [hBl]; exact e₁
  have ein : (t₁ ++ (sW ++ t₃)).letters =
      T.word (bendWord K (a :: W)) (leftLift T.σ (bendWord K (a :: W)) ρ) := by
    change _ = T.word ([K.dual a] ++ (bendWord K W ++ [a])) (leftLift T.σ ([K.dual a] ++ (bendWord K W ++ [a])) ρ)
    rw [T.word_tensorOut, T.word_tensorOut, SelWord.letters_append, SelWord.letters_append, e₁in, eW, e₃]
  have ep : (t₁ ++ t₃).letters = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) := by
    rw [SelWord.letters_append, e₁, e₃]
    exact (T.word_tensorOut [K.dual a] [a] ρ).symm
  have hsv : M.leftOf (t₁ ++ (sW ++ t₃)) c = (M.leftOf sW c₂).bind (M.leftOf t₁) := by
    rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
  have hpair : M.leftOf (t₁ ++ t₃) c = M.leftOf t₁ c₂ := by
    rw [MoritaLines.leftOf_append, hc₂]; rfl
  -- the values of the two steps
  have hcomp := T.typedVal_comp (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ (bendWord K (a :: W)) ρ) ρ (v := [K.dual a, a])
    (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCap K W) (Expr.id [a]))) (K.capE a) (stringCapL K (a :: W))
    (lcn_stringCap K hA (a :: W) ρ) 1 1
  have hQl : R.TwistedBy laws 1 (datumCap (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_capE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact typedVal_twistedBy_one hA _ ρ (K.capE a) (capEL K a) (Expr.top_couponCastLabel _ _ _ _) (K.nodeTwist_cap a ρ)
  have hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word [K.dual a, a]
      (leftLift T.σ [K.dual a, a] ρ))) (wordPassage (R.refPassage laws) [])
      (datumCap (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_capE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact T.typedVal_one_rightLin hA ρ (K.capE a) (capEL K a)
  -- the constant of the pairing of `a W` as a sum over the middle basis
  have hsum : ∀ h : M.leftOf (t₁ ++ (sW ++ t₃)) c = some c,
      bendConst ML (T.typedVal laws mat A readers hreaders (leftLift T.σ (bendWord K (a :: W)) ρ) ρ
        (stringCap K (a :: W)) (stringCapL K (a :: W)) 1 1) (t₁ ++ (sW ++ t₃)) [] ein rfl c c h rfl =
      ∑ r : M.BasisIdx (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)),
        ML.basisRow (datumCap (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) r
          ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ *
        ML.basisRow (T.typedVal laws mat A readers hreaders (leftLift T.σ (bendWord K (a :: W)) ρ) ρ
          (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCap K W) (Expr.id [a])))
          ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCapL K W, (1 : R.Perms))) 1 1)
          ⟨⟨t₁ ++ (sW ++ t₃), ein⟩, c, c, M.lineIdx _ c c h, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ r := by
    intro h
    unfold bendConst
    rw [show T.typedVal laws mat A readers hreaders (leftLift T.σ (bendWord K (a :: W)) ρ) ρ (stringCap K (a :: W))
      (stringCapL K (a :: W)) 1 1 = _ from hcomp]
    erw [typedVal_capE K hA ρ a]
    exact ML.basisRow_mul _ _ _ _
  -- the row of the identities from the line of `t₁ sW t₃` into a selected word of the pair word at the zero indices
  have hlp : ∀ x ∈ t₁ ++ t₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hl₁ x) (hl₃ x)
  have hX : ∀ (h : M.leftOf (t₁ ++ (sW ++ t₃)) c = some c)
      (s'' : SelOver R (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) (ι'' : M.MIdx s''.1 c c),
      ML.basisRow (T.typedVal laws mat A readers hreaders (leftLift T.σ (bendWord K (a :: W)) ρ) ρ
          (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCap K W) (Expr.id [a])))
          ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCapL K W, (1 : R.Perms))) 1 1)
          ⟨⟨t₁ ++ (sW ++ t₃), ein⟩, c, c, M.lineIdx _ c c h, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩
          ⟨s'', c, c, ι'', ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ =
        if hs : s''.1 = t₁ ++ t₃ ∧ M.leftOf sW c₂ = some c₂ then
          bendConst ML (T.typedVal laws mat A readers hreaders (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ))
            (leftLift T.σ [a] ρ) (stringCap K W) (stringCapL K W) 1 1) sW [] eW rfl c₂ c₂ hs.2 rfl
        else 0 := by
    intro h s'' ι''
    obtain ⟨b₂, hb₂, hb⟩ := Option.bind_eq_some_iff.mp (hsv.symm.trans h)
    have hls : ∀ x ∈ s''.1, M.isLine x.1 := lines_of_letters (s''.2.trans ep.symm) hlp
    rw [basisRow_eq_mrow ML _ _ s''.1 s''.2 hls c c ι'']
    have hs2 : s''.1.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) ++
        T.word [a] (leftLift T.σ [a] ρ) := s''.2.trans (T.word_tensorOut [K.dual a] [a] ρ)
    have hlen : (T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))).length = 1 := by
      rw [T.length_word]; rfl
    have f₁ : SelWord.letters (s''.1.take 1) = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) := by
      have := letters_take_of hs2; rwa [hlen] at this
    have f₃ : SelWord.letters (s''.1.drop 1) = T.word [a] (leftLift T.σ [a] ρ) := by
      have := letters_drop_of hs2; rwa [hlen] at this
    have hdec : s''.1 = s''.1.take 1 ++ ([] ++ s''.1.drop 1) := (List.take_append_drop 1 _).symm
    have eout : SelWord.letters (s''.1.take 1 ++ ([] ++ s''.1.drop 1)) =
        T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) := by rw [← hdec]; exact s''.2
    rw [ML.mrow_congr_sel _ hdec s''.2 eout c]
    have hm₁ : ∀ x ∈ s''.1.take 1, M.isLine x.1 := fun x hx => hls x (List.mem_of_mem_take hx)
    have hm₃ : ∀ x ∈ s''.1.drop 1, M.isLine x.1 := fun x hx => hls x (List.mem_of_mem_drop hx)
    have ht₁len : t₁.length = 1 := by
      have := congrArg List.length e₁
      simpa [SelWord.letters, T.length_word] using this
    by_cases hs : s''.1 = t₁ ++ t₃
    · by_cases hW : M.leftOf sW c₂ = some c₂
      · rw [dif_pos ⟨hs, hW⟩]
        obtain rfl : b₂ = c₂ := Option.some.inj (hb₂.symm.trans hW)
        have ht₁ : s''.1.take 1 = t₁ := by rw [hs]; exact List.take_left' ht₁len
        have ht₃ : s''.1.drop 1 = t₃ := by rw [hs]; exact List.drop_left' ht₁len
        rw [ML.mrow_congr_sel _ (show s''.1.take 1 ++ ([] ++ s''.1.drop 1) = t₁ ++ ([] ++ t₃) by rw [ht₁, ht₃]) eout
          (by rw [← ht₁, ← ht₃]; exact eout) c]
        exact (mrow_idTensor_zero ML hA hT ρ (stringCap K W) (stringCapL K W) (lcn_stringCap K hA (a :: W) ρ).1
          (by rw [wordPerm_bendWord]; rfl) t₁ sW [] t₃ e₁' eW rfl e₃ ein _ hl₁ hlW (fun _ h => absurd h (by simp))
          hl₃ c b₂ b₂ c hc₂ hW rfl hb h).trans (bendConst_eq_mrow ML _ _ _ _ _ _ _ _ _).symm
      · rw [dif_neg (fun hh => hW hh.2)]
        have hne : M.leftOf ([] : SelWord R) b₂ ≠ some b₂ → False := fun hh => hh rfl
        have hb₂c : b₂ ≠ c₂ := fun e => hW (e ▸ hb₂)
        have ht₁ : s''.1.take 1 = t₁ := by rw [hs]; exact List.take_left' ht₁len
        have ht₃ : s''.1.drop 1 = t₃ := by rw [hs]; exact List.drop_left' ht₁len
        rw [ML.mrow_congr_sel _ (show s''.1.take 1 ++ ([] ++ s''.1.drop 1) = t₁ ++ ([] ++ t₃) by rw [ht₁, ht₃]) eout
          (by rw [← ht₁, ← ht₃]; exact eout) c]
        exact mrow_idTensor_zero_offMid ML hA hT ρ (stringCap K W) (stringCapL K W) (lcn_stringCap K hA (a :: W) ρ).1
          (by rw [wordPerm_bendWord]; rfl) t₁ sW [] t₃ e₁' eW rfl e₃ ein _ hl₁ hlW (fun _ h => absurd h (by simp))
          hl₃ c b₂ c₂ c hc₂ hb₂ (fun e => hb₂c (Option.some.inj e).symm) hb h
    · rw [dif_neg (fun hh => hs hh.1)]
      refine mrow_idTensor_zero_off ML hA hT ρ (stringCap K W) (stringCapL K W) (lcn_stringCap K hA (a :: W) ρ).1
        (by rw [wordPerm_bendWord]; rfl) t₁ sW t₃ (s''.1.take 1) [] (s''.1.drop 1) e₁' eW e₃ f₁ rfl f₃ ein eout
        hl₁ hlW hl₃ hm₁ (fun _ h => absurd h (by simp)) hm₃ ?_ c b₂ c₂ c hc₂ hb₂ hb h
      by_contra hcon
      push_neg at hcon
      apply hs
      rw [← List.take_append_drop 1 s''.1, hcon.1, hcon.2]
  unfold capConst letterCapConst
  rw [dif_pos ein, dif_pos eW, dif_pos ep]
  by_cases h : M.leftOf (t₁ ++ (sW ++ t₃)) c = some c
  · rw [dif_pos h, hsum h]
    by_cases hW : M.leftOf sW c₂ = some c₂
    · have hr : M.leftOf t₁ c₂ = some c := by rw [hsv, hW] at h; exact h
      have hp : M.leftOf (t₁ ++ t₃) c = some c := hpair.trans hr
      rw [dif_pos hp, dif_pos hW]
      rw [Finset.sum_eq_single ⟨⟨t₁ ++ t₃, ep⟩, c, c, M.lineIdx _ c c hp, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩]
      · rw [hX h, dif_pos ⟨rfl, hW⟩]
        rfl
      · rintro ⟨s'', b', c', ι'', j, k⟩ _ hne
        by_cases hz : ML.basisRow (datumCap (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
            ⟨s'', b', c', ι'', j, k⟩
            ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ = 0
        · rw [hz, zero_mul]
        obtain ⟨hb', hc', hj, hk⟩ := basisRow_bend_supp' ML hQl hQr _ _ _ _ _ _ _ _ _ _ hz
        subst hb' hc'
        simp only at hj hk
        subst hj hk
        rw [hX h, dif_neg, mul_zero]
        rintro ⟨hs, -⟩
        apply hne
        have hs' : s'' = ⟨t₁ ++ t₃, ep⟩ := Subtype.ext hs
        subst hs'
        have := M.midx_subsingleton (t₁ ++ t₃) hlp c' c'
        rw [Subsingleton.elim ι'' (M.lineIdx _ c' c' hp)]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [dif_neg hW, mul_zero]
      refine Finset.sum_eq_zero ?_
      rintro ⟨s'', b', c', ι'', j, k⟩ _
      by_cases hz : ML.basisRow (datumCap (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
            ⟨s'', b', c', ι'', j, k⟩
          ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ = 0
      · rw [hz, zero_mul]
      obtain ⟨hb', hc', hj, hk⟩ := basisRow_bend_supp' ML hQl hQr _ _ _ _ _ _ _ _ _ _ hz
      subst hb' hc'
      simp only at hj hk
      subst hj hk
      rw [hX h, dif_neg (fun hh => hW hh.2), mul_zero]
  · rw [dif_neg h]
    by_cases hp : M.leftOf (t₁ ++ t₃) c = some c
    · rw [dif_pos hp, dif_neg, mul_zero]
      intro hW
      apply h
      rw [hsv, hW]
      exact hpair.symm.trans hp
    · rw [dif_neg hp, zero_mul]

/-- **The constant of the cup of a string** at the right lift `ρ`, the numbers `sv` of the letters of its bend word
and the station `c`: the row of its value from the unit of `𝒩` at `(c, c)` to the line of `sv` there, at the zero
indices; zero where the matching of `sv` does not return `c`. -/
def cupConst (ρ : H) (U : List (Fin n)) (sv : SelWord R) (c : Fin M.blocks) : L.K :=
  if e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ) then
    (if h : M.leftOf sv c = some c then
      bendConst ML (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (stringCup K U)
        (stringCupL K U) 1 1) [] sv rfl e c c rfl h else 0) else 0

/-- **The constants of nested cups multiply** (Rule 3: "the scalars of nested cups multiply"). -/
theorem cupConst_cons (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (W : List (Fin n)) (t₁ sW t₃ : SelWord R)
    (e₁ : t₁.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)))
    (eW : sW.letters = T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ)))
    (e₃ : t₃.letters = T.word [a] (leftLift T.σ [a] ρ)) (hl₁ : ∀ x ∈ t₁, M.isLine x.1)
    (hlW : ∀ x ∈ sW, M.isLine x.1) (hl₃ : ∀ x ∈ t₃, M.isLine x.1) (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf t₃ c = some c₂) :
    cupConst ML K hreaders ρ (a :: W) (t₁ ++ (sW ++ t₃)) c =
      letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) (t₁ ++ t₃) c *
        cupConst ML K hreaders (leftLift T.σ [a] ρ) W sW c₂ := by
  have hpw := wordPerm_bendWord (T := T) K W
  have hBl : leftLift T.σ (bendWord K W ++ [a]) ρ = leftLift T.σ [a] ρ := by
    rw [leftLift_append]; simp only [leftLift, hpw, inv_one, one_mul]
  have e₁' : t₁.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ ([] ++ [a]) ρ)) := e₁
  have e₁out : t₁.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ (bendWord K W ++ [a]) ρ)) := by
    rw [hBl]; exact e₁
  have eout : (t₁ ++ (sW ++ t₃)).letters =
      T.word (bendWord K (a :: W)) (leftLift T.σ (bendWord K (a :: W)) ρ) := by
    change _ = T.word ([K.dual a] ++ (bendWord K W ++ [a])) (leftLift T.σ ([K.dual a] ++ (bendWord K W ++ [a])) ρ)
    rw [T.word_tensorOut, T.word_tensorOut, SelWord.letters_append, SelWord.letters_append, e₁out, eW, e₃]
  have ep : (t₁ ++ t₃).letters = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) := by
    rw [SelWord.letters_append, e₁, e₃]
    exact (T.word_tensorOut [K.dual a] [a] ρ).symm
  have hsv : M.leftOf (t₁ ++ (sW ++ t₃)) c = (M.leftOf sW c₂).bind (M.leftOf t₁) := by
    rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
  have hpair : M.leftOf (t₁ ++ t₃) c = M.leftOf t₁ c₂ := by
    rw [MoritaLines.leftOf_append, hc₂]; rfl
  have hcomp := T.typedVal_comp (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ [] ρ) ρ (v := [K.dual a, a]) (K.cupE a)
    (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCup K W) (Expr.id [a]))) (stringCupL K (a :: W))
    (lcn_stringCup K hA (a :: W) ρ) 1 1
  have hQl : R.TwistedBy laws 1 (datumCup (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_cupE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact typedVal_twistedBy_one hA _ ρ (K.cupE a) (cupEL K a) (Expr.top_couponCastLabel _ _ _ _) (K.nodeTwist_cup a ρ)
  have hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
      (datumCup (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_cupE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact T.typedVal_one_rightLin hA ρ (K.cupE a) (cupEL K a)
  have hsum : ∀ h : M.leftOf (t₁ ++ (sW ++ t₃)) c = some c,
      bendConst ML (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ
        (stringCup K (a :: W)) (stringCupL K (a :: W)) 1 1) [] (t₁ ++ (sW ++ t₃)) rfl eout c c rfl h =
      ∑ r : M.BasisIdx (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)),
        ML.basisRow (T.typedVal laws mat A readers hreaders (leftLift T.σ [K.dual a, a] ρ) ρ
          (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCup K W) (Expr.id [a])))
          ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCupL K W, (1 : R.Perms))) 1 1) r
          ⟨⟨t₁ ++ (sW ++ t₃), eout⟩, c, c, M.lineIdx _ c c h, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ *
        ML.basisRow (datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
          ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ r := by
    intro h
    unfold bendConst
    rw [show T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (stringCup K (a :: W))
      (stringCupL K (a :: W)) 1 1 = _ from hcomp]
    erw [typedVal_cupE K hA ρ a]
    exact ML.basisRow_mul _ _ _ _
  have hlp : ∀ x ∈ t₁ ++ t₃, M.isLine x.1 := fun x hx => (List.mem_append.mp hx).elim (hl₁ x) (hl₃ x)
  have hlo : ∀ x ∈ t₁ ++ (sW ++ t₃), M.isLine x.1 := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hl₁ x h
    · rcases List.mem_append.mp h with h | h
      · exact hlW x h
      · exact hl₃ x h
  have ht₁len : t₁.length = 1 := by
    have := congrArg List.length e₁
    simpa [SelWord.letters, T.length_word] using this
  have hX : ∀ (h : M.leftOf (t₁ ++ (sW ++ t₃)) c = some c)
      (s'' : SelOver R (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) (ι'' : M.MIdx s''.1 c c),
      ML.basisRow (T.typedVal laws mat A readers hreaders (leftLift T.σ [K.dual a, a] ρ) ρ
          (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCup K W) (Expr.id [a])))
          ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCupL K W, (1 : R.Perms))) 1 1)
          ⟨s'', c, c, ι'', ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩
          ⟨⟨t₁ ++ (sW ++ t₃), eout⟩, c, c, M.lineIdx _ c c h, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ =
        if hs : s''.1 = t₁ ++ t₃ ∧ M.leftOf sW c₂ = some c₂ then
          bendConst ML (T.typedVal laws mat A readers hreaders (leftLift T.σ [] (leftLift T.σ [a] ρ))
            (leftLift T.σ [a] ρ) (stringCup K W) (stringCupL K W) 1 1) [] sW rfl eW c₂ c₂ rfl hs.2
        else 0 := by
    intro h s'' ι''
    have hls : ∀ x ∈ s''.1, M.isLine x.1 := lines_of_letters (s''.2.trans ep.symm) hlp
    have hs''c : M.leftOf s''.1 c = some c :=
      (M.leftOf_eq_some_iff s''.1 c c).mpr ⟨ι'', M.leftIdx_of_isLine s''.1 hls c c ι''⟩
    have eout' : (t₁ ++ (sW ++ t₃)).letters =
        T.word ([K.dual a] ++ (bendWord K W ++ [a])) (leftLift T.σ ([K.dual a] ++ (bendWord K W ++ [a])) ρ) := eout
    refine Eq.trans (basisRow_eq_mrow ML _ _ _ eout' hlo c c _ _ _) ?_
    have hs2 : s''.1.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) ++
        T.word [a] (leftLift T.σ [a] ρ) := s''.2.trans (T.word_tensorOut [K.dual a] [a] ρ)
    have hlen : (T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))).length = 1 := by
      rw [T.length_word]; rfl
    have f₁ : SelWord.letters (s''.1.take 1) = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) := by
      have := letters_take_of hs2; rwa [hlen] at this
    have f₃ : SelWord.letters (s''.1.drop 1) = T.word [a] (leftLift T.σ [a] ρ) := by
      have := letters_drop_of hs2; rwa [hlen] at this
    have hdec : s''.1 = s''.1.take 1 ++ ([] ++ s''.1.drop 1) := (List.take_append_drop 1 _).symm
    have ein : SelWord.letters (s''.1.take 1 ++ ([] ++ s''.1.drop 1)) =
        T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) := by rw [← hdec]; exact s''.2
    have hin : M.leftOf (s''.1.take 1 ++ ([] ++ s''.1.drop 1)) c = some c := by rw [← hdec]; exact hs''c
    refine Eq.trans (congrArg (fun P => ML.mrow _ _ eout' c P ⟨c, ⟨0, hsize c⟩⟩ ⟨c, ⟨0, hsize c⟩⟩)
      (pt_eq_linePt s'' hls c c ι'' _ hdec ein hin)) ?_
    have hm₁ : ∀ x ∈ s''.1.take 1, M.isLine x.1 := fun x hx => hls x (List.mem_of_mem_take hx)
    have hm₃ : ∀ x ∈ s''.1.drop 1, M.isLine x.1 := fun x hx => hls x (List.mem_of_mem_drop hx)
    obtain ⟨b₃, hb₃, hb₃'⟩ : ∃ b₃, M.leftOf (s''.1.drop 1) c = some b₃ ∧ M.leftOf (s''.1.take 1) b₃ = some c := by
      have h' := hin
      rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append] at h'
      rcases hq : M.leftOf (s''.1.drop 1) c with _ | b₃
      · rw [hq] at h'; exact absurd h' (by simp)
      · rw [hq] at h'; exact ⟨b₃, rfl, h'⟩
    by_cases hs : s''.1 = t₁ ++ t₃
    · have ht₁ : s''.1.take 1 = t₁ := by rw [hs]; exact List.take_left' ht₁len
      have ht₃ : s''.1.drop 1 = t₃ := by rw [hs]; exact List.drop_left' ht₁len
      obtain rfl : b₃ = c₂ := Option.some.inj (hb₃.symm.trans (ht₃ ▸ hc₂))
      have hb₁ : M.leftOf t₁ b₃ = some c := ht₁ ▸ hb₃'
      have hin₂ : M.leftOf (t₁ ++ ([] ++ t₃)) c = some c := by rw [← ht₁, ← ht₃]; exact hin
      have hpt₂ : linePt (hsize := hsize) _ (s''.1.take 1 ++ ([] ++ s''.1.drop 1)) ein c c hin =
          linePt (hsize := hsize) _ (t₁ ++ ([] ++ t₃)) ep c c hin₂ := by
        exact linePt_sel_congr (by rw [ht₁, ht₃]) _ _ c c hin hin₂
      refine Eq.trans (congrArg (fun P => ML.mrow _ _ eout' c P ⟨c, ⟨0, hsize c⟩⟩ ⟨c, ⟨0, hsize c⟩⟩) hpt₂) ?_
      by_cases hW : M.leftOf sW b₃ = some b₃
      · rw [dif_pos ⟨hs, hW⟩]
        exact (mrow_idTensor_zero ML hA hT ρ (stringCup K W) (stringCupL K W) (lcn_stringCup K hA (a :: W) ρ).2.1
          (by rw [wordPerm_bendWord]; rfl) t₁ [] sW t₃ e₁out rfl eW e₃ ep eout' hl₁
          (fun _ h => absurd h (by simp)) hlW hl₃ c b₃ b₃ c hc₂ rfl hW hb₁ hin₂).trans
          (bendConst_eq_mrow ML _ _ _ _ _ _ _ _ _).symm
      · rw [dif_neg (fun hh => hW hh.2)]
        exact mrow_idTensor_zero_offMid ML hA hT ρ (stringCup K W) (stringCupL K W) (lcn_stringCup K hA (a :: W) ρ).2.1
          (by rw [wordPerm_bendWord]; rfl) t₁ [] sW t₃ e₁out rfl eW e₃ ep eout' hl₁
          (fun _ h => absurd h (by simp)) hlW hl₃ c b₃ b₃ c hc₂ rfl hW hb₁ hin₂
    · rw [dif_neg (fun hh => hs hh.1)]
      refine mrow_idTensor_zero_off ML hA hT ρ (stringCup K W) (stringCupL K W) (lcn_stringCup K hA (a :: W) ρ).2.1
        (by rw [wordPerm_bendWord]; rfl) (s''.1.take 1) [] (s''.1.drop 1) t₁ sW t₃ (by rw [hBl]; exact f₁) rfl f₃
        e₁out eW e₃ ein eout'
        hm₁ (fun _ h => absurd h (by simp)) hm₃ hl₁ hlW hl₃ ?_ c b₃ b₃ c hb₃ rfl hb₃' hin
      by_contra hcon
      push_neg at hcon
      apply hs
      rw [← List.take_append_drop 1 s''.1, ← hcon.1, ← hcon.2]
  unfold cupConst letterCupConst
  rw [dif_pos eout, dif_pos eW, dif_pos ep]
  by_cases h : M.leftOf (t₁ ++ (sW ++ t₃)) c = some c
  · rw [dif_pos h, hsum h]
    by_cases hW : M.leftOf sW c₂ = some c₂
    · have hr : M.leftOf t₁ c₂ = some c := by rw [hsv, hW] at h; exact h
      have hp : M.leftOf (t₁ ++ t₃) c = some c := hpair.trans hr
      rw [dif_pos hp, dif_pos hW]
      rw [Finset.sum_eq_single ⟨⟨t₁ ++ t₃, ep⟩, c, c, M.lineIdx _ c c hp, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩]
      · rw [hX h, dif_pos ⟨rfl, hW⟩, mul_comm]
        rfl
      · rintro ⟨s'', b', c', ι'', j, k⟩ _ hne
        by_cases hz : ML.basisRow (datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
            ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ ⟨s'', b', c', ι'', j, k⟩ = 0
        · rw [hz, mul_zero]
        obtain ⟨hb', hc', hj, hk⟩ := basisRow_bend_supp ML hQl hQr _ _ _ _ _ _ _ _ _ _ hz
        subst hb' hc'
        simp only at hj hk
        subst hj hk
        rw [hX h, dif_neg, zero_mul]
        rintro ⟨hs, -⟩
        apply hne
        have hs' : s'' = ⟨t₁ ++ t₃, ep⟩ := Subtype.ext hs
        subst hs'
        have := M.midx_subsingleton (t₁ ++ t₃) hlp c c
        rw [Subsingleton.elim ι'' (M.lineIdx _ c c hp)]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [dif_neg hW, mul_zero]
      refine Finset.sum_eq_zero ?_
      rintro ⟨s'', b', c', ι'', j, k⟩ _
      by_cases hz : ML.basisRow (datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
          ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ ⟨s'', b', c', ι'', j, k⟩ = 0
      · rw [hz, mul_zero]
      obtain ⟨hb', hc', hj, hk⟩ := basisRow_bend_supp ML hQl hQr _ _ _ _ _ _ _ _ _ _ hz
      subst hb' hc'
      simp only at hj hk
      subst hj hk
      rw [hX h, dif_neg (fun hh => hW hh.2), zero_mul]
  · rw [dif_neg h]
    by_cases hp : M.leftOf (t₁ ++ t₃) c = some c
    · rw [dif_pos hp, dif_neg, mul_zero]
      intro hW
      apply h
      rw [hsv, hW]
      exact hpair.symm.trans hp
    · rw [dif_neg hp, zero_mul]

/-- **The pairing of the empty string has the constant one.** -/
theorem capConst_nil (hA : TwistLaws R A act) (ρ : H) (c : Fin M.blocks) :
    capConst ML K hreaders ρ [] [] c = 1 := by
  unfold capConst
  rw [dif_pos (show SelWord.letters ([] : SelWord R) = T.word (bendWord K []) (leftLift T.σ (bendWord K []) ρ)
      from rfl),
    dif_pos (show M.leftOf ([] : SelWord R) c = some c from rfl)]
  unfold bendConst
  change ML.basisRow (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (Expr.id (S := S) [])
    (1 : R.Perms) 1 1) _ _ = 1
  rw [typedVal_id hA]
  unfold MultLines.basisRow
  rw [Matrix.one_mulVec]
  exact (ML.basisCoef_basisVec _ _).trans (if_pos rfl)

/-- **The letters of the pairing of a string**, the constant of each letter with the summand at which it stands: the
pair word of the letter `a` at its lift, the numbers of its two legs, and the station; the inner string at the lift
past `a` and the summand that the matching of the right leg gives. -/
def bendFactors : H → List (Fin n) → SelWord R → Fin M.blocks → List (List (Fin R.letters) × SelWord R × Fin M.blocks)
  | _, [], _, _ => []
  | ρ, a :: W, sv, c =>
      (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ), sv.take 1 ++ (sv.drop 1).drop (bendWord K W).length, c) ::
        bendFactors (leftLift T.σ [a] ρ) W ((sv.drop 1).take (bendWord K W).length)
          ((M.leftOf ((sv.drop 1).drop (bendWord K W).length) c).getD c)

/-- **The constant of the pairing of a string is the product of the constants of its letters** (Rule 3: "the scalars
of nested cups multiply"), each determined by its pair word, the numbers of its legs and the summand at which it
stands. -/
theorem capConst_eq_prod (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks),
      sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ) → (∀ x ∈ sv, M.isLine x.1) →
      capConst ML K hreaders ρ U sv c =
        ((bendFactors K ρ U sv c).map fun x => letterCapConst ML x.1 x.2.1 x.2.2).prod
  | [], ρ, sv, c, e, _ => by
      have h0 : sv = [] := List.map_eq_nil_iff.mp e
      subst h0
      rw [capConst_nil ML K hreaders hA]
      rfl
  | a :: W, ρ, sv, c, e, hl => by
      have hpw := wordPerm_bendWord (T := T) K W
      have hBl : leftLift T.σ (bendWord K W ++ [a]) ρ = leftLift T.σ [a] ρ := by
        rw [leftLift_append]; simp only [leftLift, hpw, inv_one, one_mul]
      have hsplit : sv.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) ++
          (T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ)) ++
            T.word [a] (leftLift T.σ [a] ρ)) := by
        rw [e]
        change T.word ([K.dual a] ++ (bendWord K W ++ [a])) (leftLift T.σ ([K.dual a] ++ (bendWord K W ++ [a])) ρ) = _
        rw [T.word_tensorOut, T.word_tensorOut, hBl]
      have hl1 : (T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))).length = 1 := by
        rw [T.length_word]; rfl
      have hlB : (T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ))).length =
          (bendWord K W).length := T.length_word _ _
      have e₁ := letters_take_of hsplit
      have erest := letters_drop_of hsplit
      rw [hl1] at e₁ erest
      have eW := letters_take_of erest
      have e₃ := letters_drop_of erest
      rw [hlB] at eW e₃
      have hsv : sv = sv.take 1 ++ ((sv.drop 1).take (bendWord K W).length ++
          (sv.drop 1).drop (bendWord K W).length) := by
        rw [List.take_append_drop, List.take_append_drop]
      have hl₁ : ∀ x ∈ sv.take 1, M.isLine x.1 := fun x hx => hl x (List.mem_of_mem_take hx)
      have hlW : ∀ x ∈ (sv.drop 1).take (bendWord K W).length, M.isLine x.1 :=
        fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have hl₃ : ∀ x ∈ (sv.drop 1).drop (bendWord K W).length, M.isLine x.1 :=
        fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_drop hx))
      rw [bendFactors, List.map_cons, List.prod_cons]
      rcases hc₂ : M.leftOf ((sv.drop 1).drop (bendWord K W).length) c with _ | c₂
      · have h0 : M.leftOf sv c = none := by
          rw [hsv, MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
        have h0' : M.leftOf (sv.take 1 ++ (sv.drop 1).drop (bendWord K W).length) c = none := by
          rw [MoritaLines.leftOf_append, hc₂]; rfl
        have hz : capConst ML K hreaders ρ (a :: W) sv c = 0 := by
          unfold capConst
          rw [dif_pos e, dif_neg (by rw [h0]; simp)]
        have hz' : letterCapConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
            (sv.take 1 ++ (sv.drop 1).drop (bendWord K W).length) c = 0 := by
          unfold letterCapConst
          split_ifs with h1 h2
          · rw [h0'] at h2; simp at h2
          · rfl
          · rfl
        rw [hz, hz', zero_mul]
      · have key := capConst_cons ML K hreaders hA hT ρ a W (sv.take 1) ((sv.drop 1).take (bendWord K W).length)
          ((sv.drop 1).drop (bendWord K W).length) e₁ eW e₃ hl₁ hlW hl₃ c c₂ hc₂
        rw [← hsv] at key
        rw [key, Option.getD_some, capConst_eq_prod hA hT W (leftLift T.σ [a] ρ) _ c₂ eW hlW]


/-- **The cup of the empty string has the constant one.** -/
theorem cupConst_nil (hA : TwistLaws R A act) (ρ : H) (c : Fin M.blocks) :
    cupConst ML K hreaders ρ [] [] c = 1 := by
  unfold cupConst
  rw [dif_pos (show SelWord.letters ([] : SelWord R) = T.word (bendWord K []) (leftLift T.σ (bendWord K []) ρ)
      from rfl),
    dif_pos (show M.leftOf ([] : SelWord R) c = some c from rfl)]
  unfold bendConst
  change ML.basisRow (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (Expr.id (S := S) [])
    (1 : R.Perms) 1 1) _ _ = 1
  rw [typedVal_id hA]
  unfold MultLines.basisRow
  rw [Matrix.one_mulVec]
  exact (ML.basisCoef_basisVec _ _).trans (if_pos rfl)

/-- **The constant of the cup of a string is the product of the constants of its letters** (Rule 3: "the scalars
of nested cups multiply"), each determined by its pair word, the numbers of its legs and the summand at which it
stands. -/
theorem cupConst_eq_prod (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks),
      sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ) → (∀ x ∈ sv, M.isLine x.1) →
      cupConst ML K hreaders ρ U sv c =
        ((bendFactors K ρ U sv c).map fun x => letterCupConst ML x.1 x.2.1 x.2.2).prod
  | [], ρ, sv, c, e, _ => by
      have h0 : sv = [] := List.map_eq_nil_iff.mp e
      subst h0
      rw [cupConst_nil ML K hreaders hA]
      rfl
  | a :: W, ρ, sv, c, e, hl => by
      have hpw := wordPerm_bendWord (T := T) K W
      have hBl : leftLift T.σ (bendWord K W ++ [a]) ρ = leftLift T.σ [a] ρ := by
        rw [leftLift_append]; simp only [leftLift, hpw, inv_one, one_mul]
      have hsplit : sv.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) ++
          (T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ)) ++
            T.word [a] (leftLift T.σ [a] ρ)) := by
        rw [e]
        change T.word ([K.dual a] ++ (bendWord K W ++ [a])) (leftLift T.σ ([K.dual a] ++ (bendWord K W ++ [a])) ρ) = _
        rw [T.word_tensorOut, T.word_tensorOut, hBl]
      have hl1 : (T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))).length = 1 := by
        rw [T.length_word]; rfl
      have hlB : (T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ))).length =
          (bendWord K W).length := T.length_word _ _
      have e₁ := letters_take_of hsplit
      have erest := letters_drop_of hsplit
      rw [hl1] at e₁ erest
      have eW := letters_take_of erest
      have e₃ := letters_drop_of erest
      rw [hlB] at eW e₃
      have hsv : sv = sv.take 1 ++ ((sv.drop 1).take (bendWord K W).length ++
          (sv.drop 1).drop (bendWord K W).length) := by
        rw [List.take_append_drop, List.take_append_drop]
      have hl₁ : ∀ x ∈ sv.take 1, M.isLine x.1 := fun x hx => hl x (List.mem_of_mem_take hx)
      have hlW : ∀ x ∈ (sv.drop 1).take (bendWord K W).length, M.isLine x.1 :=
        fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have hl₃ : ∀ x ∈ (sv.drop 1).drop (bendWord K W).length, M.isLine x.1 :=
        fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_drop hx))
      rw [bendFactors, List.map_cons, List.prod_cons]
      rcases hc₂ : M.leftOf ((sv.drop 1).drop (bendWord K W).length) c with _ | c₂
      · have h0 : M.leftOf sv c = none := by
          rw [hsv, MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
        have h0' : M.leftOf (sv.take 1 ++ (sv.drop 1).drop (bendWord K W).length) c = none := by
          rw [MoritaLines.leftOf_append, hc₂]; rfl
        have hz : cupConst ML K hreaders ρ (a :: W) sv c = 0 := by
          unfold cupConst
          rw [dif_pos e, dif_neg (by rw [h0]; simp)]
        have hz' : letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
            (sv.take 1 ++ (sv.drop 1).drop (bendWord K W).length) c = 0 := by
          unfold letterCupConst
          split_ifs with h1 h2
          · rw [h0'] at h2; simp at h2
          · rfl
          · rfl
        rw [hz, hz', zero_mul]
      · have key := cupConst_cons ML K hreaders hA hT ρ a W (sv.take 1) ((sv.drop 1).take (bendWord K W).length)
          ((sv.drop 1).drop (bendWord K W).length) e₁ eW e₃ hl₁ hlW hl₃ c c₂ hc₂
        rw [← hsv] at key
        rw [key, Option.getD_some, cupConst_eq_prod hA hT W (leftLift T.σ [a] ρ) _ c₂ eW hlW]

omit ML in
/-- **Every factor of the pairing of a string is a letter**: its pair word is that of a letter of the string at a
lift, and its selected word has the letters of the pair word and line letters. -/
theorem bendFactors_spec : ∀ (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks),
    sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ) → (∀ x ∈ sv, M.isLine x.1) →
    ∀ x ∈ bendFactors K ρ U sv c, ∃ (ρ' : H) (a : Fin n),
      x.1 = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ') ∧ x.2.1.letters = x.1 ∧ ∀ y ∈ x.2.1, M.isLine y.1
  | [], _, _, _, _, _, x, hx => absurd hx (by simp [bendFactors])
  | a :: W, ρ, sv, c, e, hl, x, hx => by
      have hpw := wordPerm_bendWord (T := T) K W
      have hBl : leftLift T.σ (bendWord K W ++ [a]) ρ = leftLift T.σ [a] ρ := by
        rw [leftLift_append]; simp only [leftLift, hpw, inv_one, one_mul]
      have hsplit : sv.letters = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) ++
          (T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ)) ++
            T.word [a] (leftLift T.σ [a] ρ)) := by
        rw [e]
        change T.word ([K.dual a] ++ (bendWord K W ++ [a])) (leftLift T.σ ([K.dual a] ++ (bendWord K W ++ [a])) ρ) = _
        rw [T.word_tensorOut, T.word_tensorOut, hBl]
      have hl1 : (T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))).length = 1 := by
        rw [T.length_word]; rfl
      have hlB : (T.word (bendWord K W) (leftLift T.σ (bendWord K W) (leftLift T.σ [a] ρ))).length =
          (bendWord K W).length := T.length_word _ _
      have e₁ := letters_take_of hsplit
      have erest := letters_drop_of hsplit
      rw [hl1] at e₁ erest
      have eW := letters_take_of erest
      have e₃ := letters_drop_of erest
      rw [hlB] at eW e₃
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨ρ, a, rfl, ?_, ?_⟩
        · change SelWord.letters (sv.take 1 ++ (sv.drop 1).drop (bendWord K W).length) = _
          rw [SelWord.letters_append, e₁, e₃]
          exact (T.word_tensorOut [K.dual a] [a] ρ).symm
        · intro y hy
          rcases List.mem_append.mp hy with h | h
          · exact hl y (List.mem_of_mem_take h)
          · exact hl y (List.mem_of_mem_drop (List.mem_of_mem_drop h))
      · exact bendFactors_spec W _ _ _ eW (fun y hy => hl y (List.mem_of_mem_drop (List.mem_of_mem_take hy))) x hx

/-- The pairing of the parts `Y Y^∨ = bendWord U` of a front `L₀ Y Y^∨ R₀`, between identities. -/
abbrev pairingE (L₀ R₀ U : List (Fin n)) : Expr S (L₀ ++ (bendWord K U ++ R₀)) (L₀ ++ ([] ++ R₀)) :=
  Expr.tensor (Expr.id L₀) (Expr.tensor (stringCap K U) (Expr.id R₀))

/-- The labels of the pairing between identities: the list `1` at every node. -/
abbrev pairingEL (L₀ R₀ U : List (Fin n)) : Expr.Labels R.Perms readers (pairingE K L₀ R₀ U) :=
  ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), stringCapL K U, (1 : R.Perms)))

/-- **Rule 3 for a pairing** (Lemma 14.52): let the disc `Δ` be obtained from the disc `Δ'`, of term `D'` with the
front `L₀ Y Y^∨ R₀`, by the pairing of the two adjacent parts `Y Y^∨` of the bend word of the string `U`; the value of
`Δ'` is read with the projection of its front, the reader layer `ℓR` at the numbers `s₁ sg s₃` of the letters of its
front. Then at the station `c` the value of `Δ` is `κ'` times the value of `Δ'` at the same station,
`val_Δ(z, c) = κ' · val_Δ'(z, c)`, where `κ' = capConst … U sg c₂` is the constant of the pairing at the summand `c₂`
that the matching of the numbered string `R₀` on the right gives (`capConst_eq_prod`: a product of constants of the
letters). -/
theorem rule3_pairing (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ : List (Fin n)}
    (U : List (Fin n)) (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀))) (μ' : Expr.Labels R.Perms readers D')
    (k k₂ : R.Perms) (ℓR : Expr.Labels R.Perms readers (readsOn (S := S) (L₀ ++ (bendWord K U ++ R₀))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U))) (k, μ', (k₂, ℓR, pairingEL K L₀ R₀ U)))
    (s₁ sg s₃ : SelWord R) (e₁ : s₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ ([] ++ R₀) ρ)))
    (eg : sg.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
    (e₃ : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ))
    (ein : (s₁ ++ (sg ++ s₃)).letters =
      T.word (L₀ ++ (bendWord K U ++ R₀)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ))
    (eout : (s₁ ++ ([] ++ s₃)).letters = T.word (L₀ ++ ([] ++ R₀)) (leftLift T.σ (L₀ ++ ([] ++ R₀)) ρ))
    (hpos : R.Agree (T.word (L₀ ++ (bendWord K U ++ R₀)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ))
      (LiftedLetters.readsPosL readers _ ℓR) (R.posOf (s₁ ++ (sg ++ s₃))))
    (hl₁ : ∀ x ∈ s₁, M.isLine x.1) (hlg : ∀ x ∈ sg, M.isLine x.1) (hl₃ : ∀ x ∈ s₃, M.isLine x.1)
    (b c₂ c : Fin M.blocks) (hc₂ : M.leftOf s₃ c = some c₂) (hW : M.leftOf sg c₂ = some c₂)
    (hb : M.leftOf s₁ c₂ = some b) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ p ρ) ρ
        (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U))) (k, μ', (k₂, ℓR, pairingEL K L₀ R₀ U)) 1 1)
        (s₁ ++ ([] ++ s₃)) eout c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U sg c₂ •
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ p ρ) ρ D' μ' 1 1) (s₁ ++ (sg ++ s₃)) ein c := by
  have hut : wordPerm T.σ (bendWord K U) = wordPerm T.σ ([] : List (Fin n)) := by
    rw [wordPerm_bendWord]; rfl
  have hin : M.leftOf (s₁ ++ (sg ++ s₃)) c = some b := by
    rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]
    change (M.leftOf sg c₂).bind _ = _
    rw [hW]; exact hb
  have hout : M.leftOf (s₁ ++ ([] ++ s₃)) c = some b := by
    rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; exact hb
  have hl' : ∀ x ∈ s₁ ++ (sg ++ s₃), M.isLine x.1 := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hl₁ x h
    · rcases List.mem_append.mp h with h | h
      · exact hlg x h
      · exact hl₃ x h
  rw [T.typedVal_comp hA _ ρ D' _ _ hc 1 1, T.typedVal_comp hA _ ρ _ _ _ hc.2.1 1 1,
    typedVal_readsOn hA hT ρ _ ℓR hc.2.1.1, selAt_congr_agree _ hpos, Matrix.mul_assoc]
  have hQl : R.TwistedBy laws 1 (T.typedVal laws mat A readers hreaders
      (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ) ρ (pairingE K L₀ R₀ U) (pairingEL K L₀ R₀ U) 1 1) := by
    refine typedVal_twistedBy_one hA _ ρ _ _ rfl ?_
    simp only [nodeTwist, leftLift, wordPerm_append, wordPerm_bendWord, wordPerm_nil, mul_one, inv_mul_cancel]
  rw [mrow_bend ML _ hQl (T.typedVal_one_rightLin hA ρ _ _) _ _ ein eout hl' b c hin hout]
  congr 1
  rw [bendConst_eq_mrow ML, mrow_idTensor_zero ML hA hT ρ (stringCap K U) (stringCapL K U) hc.2.1.2.1 hut s₁ sg [] s₃
    e₁ eg rfl e₃ ein eout hl₁ hlg (fun _ h => absurd h (by simp)) hl₃ b c₂ c₂ c hc₂ hW rfl hb hin]
  unfold capConst
  rw [dif_pos eg, dif_pos hW]
  exact (bendConst_eq_mrow ML _ _ _ _ _ _ _ _ _).symm


/-- **Rule 3 for a pairing, at every station** (Lemma 14.52): `val_Δ(z, c) = κ' · val_Δ'(z, c)` at every station `c`,
`κ'` the constant of the pairing at the summand that the matching of the numbered string `R₀` gives (zero where the
matching of the paired string does not return it). -/
theorem rule3_pairing_all (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ : List (Fin n)}
    (U : List (Fin n)) (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀))) (μ' : Expr.Labels R.Perms readers D')
    (k k₂ : R.Perms) (ℓR : Expr.Labels R.Perms readers (readsOn (S := S) (L₀ ++ (bendWord K U ++ R₀))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U))) (k, μ', (k₂, ℓR, pairingEL K L₀ R₀ U)))
    (s₁ sg s₃ : SelWord R) (e₁ : s₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ ([] ++ R₀) ρ)))
    (eg : sg.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
    (e₃ : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ))
    (ein : (s₁ ++ (sg ++ s₃)).letters =
      T.word (L₀ ++ (bendWord K U ++ R₀)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ))
    (eout : (s₁ ++ ([] ++ s₃)).letters = T.word (L₀ ++ ([] ++ R₀)) (leftLift T.σ (L₀ ++ ([] ++ R₀)) ρ))
    (hpos : R.Agree (T.word (L₀ ++ (bendWord K U ++ R₀)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ))
      (LiftedLetters.readsPosL readers _ ℓR) (R.posOf (s₁ ++ (sg ++ s₃))))
    (hl₁ : ∀ x ∈ s₁, M.isLine x.1) (hlg : ∀ x ∈ sg, M.isLine x.1) (hl₃ : ∀ x ∈ s₃, M.isLine x.1)
    (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ p ρ) ρ
        (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U))) (k, μ', (k₂, ℓR, pairingEL K L₀ R₀ U)) 1 1)
        (s₁ ++ ([] ++ s₃)) eout c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U sg ((M.leftOf s₃ c).getD c) •
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ p ρ) ρ D' μ' 1 1) (s₁ ++ (sg ++ s₃)) ein c := by
  have hl' : ∀ x ∈ s₁ ++ (sg ++ s₃), M.isLine x.1 := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hl₁ x h
    · rcases List.mem_append.mp h with h | h
      · exact hlg x h
      · exact hl₃ x h
  have hut : wordPerm T.σ (bendWord K U) = wordPerm T.σ ([] : List (Fin n)) := by
    rw [wordPerm_bendWord]; rfl
  rcases hc₂ : M.leftOf s₃ c with _ | c₂
  · have h0 : M.leftOf (s₁ ++ ([] ++ s₃)) c = none := by
      rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
    have h0' : M.leftOf (s₁ ++ (sg ++ s₃)) c = none := by
      rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
    rw [ML.mrow_eq_zero_of_leftOf _ _ _ c h0, ML.mrow_eq_zero_of_leftOf _ _ _ c h0', smul_zero]
  rw [Option.getD_some]
  by_cases hW : M.leftOf sg c₂ = some c₂
  · rcases hb : M.leftOf s₁ c₂ with _ | b
    · have h0 : M.leftOf (s₁ ++ ([] ++ s₃)) c = none := by
        rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; exact hb
      have h0' : M.leftOf (s₁ ++ (sg ++ s₃)) c = none := by
        rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]
        change (M.leftOf sg c₂).bind _ = _
        rw [hW]; exact hb
      rw [ML.mrow_eq_zero_of_leftOf _ _ _ c h0, ML.mrow_eq_zero_of_leftOf _ _ _ c h0', smul_zero]
    · exact rule3_pairing ML K hreaders hA hT ρ U D' μ' k k₂ ℓR hc s₁ sg s₃ e₁ eg e₃ ein eout hpos hl₁ hlg hl₃ b c₂ c
        hc₂ hW hb
  · have hz : capConst ML K hreaders (leftLift T.σ R₀ ρ) U sg c₂ = 0 := by
      unfold capConst
      rw [dif_pos eg, dif_neg hW]
    rw [hz, zero_smul]
    rw [T.typedVal_comp hA _ ρ D' _ _ hc 1 1, T.typedVal_comp hA _ ρ _ _ _ hc.2.1 1 1,
      typedVal_readsOn hA hT ρ _ ℓR hc.2.1.1, selAt_congr_agree _ hpos, Matrix.mul_assoc]
    have hQl : R.TwistedBy laws 1 (T.typedVal laws mat A readers hreaders
        (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ) ρ (pairingE K L₀ R₀ U) (pairingEL K L₀ R₀ U) 1 1) := by
      refine typedVal_twistedBy_one hA _ ρ _ _ rfl ?_
      simp only [nodeTwist, leftLift, wordPerm_append, wordPerm_bendWord, wordPerm_nil, mul_one, inv_mul_cancel]
    have hQr := T.typedVal_one_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      ρ (pairingE K L₀ R₀ U) (pairingEL K L₀ R₀ U)
    by_cases heq : M.leftOf (s₁ ++ ([] ++ s₃)) c = M.leftOf (s₁ ++ (sg ++ s₃)) c
    · rcases hout : M.leftOf (s₁ ++ ([] ++ s₃)) c with _ | b
      · rw [ML.mrow_eq_zero_of_leftOf _ _ _ c hout]
      · have hin : M.leftOf (s₁ ++ (sg ++ s₃)) c = some b := heq ▸ hout
        rw [mrow_bend ML _ hQl hQr _ _ ein eout hl' b c hin hout, bendConst_eq_mrow ML]
        have hsv : M.leftOf (s₁ ++ (sg ++ s₃)) c = (M.leftOf sg c₂).bind (M.leftOf s₁) := by
          rw [MoritaLines.leftOf_append, MoritaLines.leftOf_append, hc₂]; rfl
        obtain ⟨b₂, hb₂, hb⟩ := Option.bind_eq_some_iff.mp (hsv.symm.trans hin)
        rw [mrow_idTensor_zero_offMid ML hA hT ρ (stringCap K U) (stringCapL K U) hc.2.1.2.1 hut s₁ sg [] s₃
          e₁ eg rfl e₃ ein eout hl₁ hlg (fun _ h => absurd h (by simp)) hl₃ b b₂ c₂ c hc₂ hb₂
          (fun h => hW (by rw [hb₂]; exact congrArg some (Option.some.inj h).symm)) hb hin, zero_smul]
    · exact mrow_bend_off ML _ hQl hQr _ _ ein eout hl' c heq

/-- **Rule 3 for the disc of a bend** (Lemma 14.52): the disc of the bend of a string `U`, with the empty port, has at
every station `c` the value `κ` (`cupConst`, the product of the constants of the cups of its letters,
`cupConst_eq_prod`) in the fixed unit vectors: its value at `c` is `κ` times the unit row of the empty port at `c`. -/
theorem rule3_bend (hA : TwistLaws R A act) (ρ : H) (U : List (Fin n)) (sv : SelWord R)
    (e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) (hl : ∀ x ∈ sv, M.isLine x.1)
    (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (stringCup K U) (stringCupL K U) 1 1) sv e c =
      cupConst ML K hreaders ρ U sv c •
        ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ)))
          (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ))) L.K) [] rfl c := by
  have hQl : R.TwistedBy laws 1 (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (stringCup K U)
      (stringCupL K U) 1 1) := by
    refine typedVal_twistedBy_one hA _ ρ _ _ (top_stringCupL K U) ?_
    simp only [nodeTwist, leftLift, wordPerm_bendWord, wordPerm_nil, inv_one, one_mul, inv_mul_cancel]
  have hQr := T.typedVal_one_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (stringCup K U) (stringCupL K U)
  have h0 : M.leftOf ([] : SelWord R) c = some c := rfl
  have hsel : T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (stringCup K U) (stringCupL K U) 1 1 =
      T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ) ρ (stringCup K U) (stringCupL K U) 1 1 *
        (R.selAt laws (T.word [] (leftLift T.σ [] ρ)) (R.posOf []) *
          (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ)))
            (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ))) L.K)) := by
    have h1 : R.selAt laws (T.word [] (leftLift T.σ [] ρ)) (R.posOf []) = 1 := rfl
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [hsel]
  by_cases h : M.leftOf sv c = some c
  · rw [mrow_bend ML (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ)))
      (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ))) L.K)
      hQl hQr [] sv rfl e (fun _ h => absurd h (by simp)) c c h0 h]
    unfold cupConst
    rw [dif_pos e, dif_pos h]
  · have hz : cupConst ML K hreaders ρ U sv c = 0 := by
      unfold cupConst
      rw [dif_pos e, dif_neg h]
    rw [hz, zero_smul]
    exact mrow_bend_off ML _ hQl hQr [] sv rfl e (fun _ h => absurd h (by simp)) c (by rw [h0]; exact h)

/-- **The read cup of a letter**: the genuine cup of the pair word `a^∨ a` followed by the projections of the numbers
of its two legs. -/
abbrev readCupE (a : Fin n) : Expr S [] [K.dual a, a] :=
  Expr.comp (v := [K.dual a, a]) (K.cupE a) (readsOn [K.dual a, a])

/-- The labels of the read cup of a letter: the list `1` at the cup, the numbers `ℓR` of the legs. -/
abbrev readCupEL (a : Fin n) (ℓR : Expr.Labels R.Perms readers (readsOn (S := S) [K.dual a, a])) :
    Expr.Labels R.Perms readers (readCupE K a) :=
  ((1 : R.Perms), cupEL K a, ℓR)

/-- **The disc with the last wire `a^∨` of the port of `Δ'` bent into the front** by the cup of its letter, the other
leg `a` at the right end of the front: `T_Δ = (T_{Δ'} ⊗ 1_a) ∘ (1_p ⊗ cup)`, the numbers of the two legs projected. -/
abbrev bendFrontE {p v' : List (Fin n)} (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v') : Expr S (p ++ []) (v' ++ [a]) :=
  Expr.comp (Expr.tensor (Expr.id p) (readCupE K a))
    (castIn (List.append_assoc p [K.dual a] [a]) (Expr.tensor D' (Expr.id [a])))

/-- The labels of the disc with a bent wire: the list `k₀` of the disc, the list `g₁` of `Δ'` beside the bent leg. -/
abbrev bendFrontEL {p v' : List (Fin n)} (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v')
    (μ' : Expr.Labels R.Perms readers D') (ℓR : Expr.Labels R.Perms readers (readsOn (S := S) [K.dual a, a]))
    (k₀ g₁ : R.Perms) : Expr.Labels R.Perms readers (bendFrontE K a D') :=
  (k₀, ((1 : R.Perms), (1 : R.Perms), readCupEL K a ℓR),
    castInL (List.append_assoc p [K.dual a] [a]) (Expr.tensor D' (Expr.id [a])) (g₁, μ', (1 : R.Perms)))

/-- **Rule 3 for a wire of the port bent into the front** (Lemma 14.52): let `Δ` be obtained from `Δ'` by bending
the last wire `a^∨` of its port into the front, the other leg `a` standing at the right end of the front, the numbers
`t'`, `t` of the two legs. At the station `c` the value of `Δ`, at the line of the port `sp` (right index `0`), is
`κ'` times the value of `Δ'` at the station `c''` that the matching of the bent letter gives, at the line of the port
`sp` followed by the bent leg, `val_Δ(z, c) = κ' · val_{Δ'}(z, c'')`; `κ' = letterCupConst … [t', t] c` is the
constant of the cup of the letter (`letterCupConst_ne_zero_iff_diag`: not zero at equal numbers). -/
theorem rule3_bendFront (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {p v' : List (Fin n)}
    (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v') (μ' : Expr.Labels R.Perms readers D')
    (ℓR : Expr.Labels R.Perms readers (readsOn (S := S) [K.dual a, a])) (k₀ g₁ : R.Perms)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bendFrontE K a D')
      (bendFrontEL K a D' μ' ℓR k₀ g₁))
    (sv : SelWord R) (t t' : Σ d : Fin R.letters, Fin (R.readerCount d))
    (ev : sv.letters = T.word v' (leftLift T.σ v' (leftLift T.σ [a] ρ)))
    (et : SelWord.letters [t] = T.word [a] (leftLift T.σ [a] ρ))
    (ev' : (sv ++ [t]).letters = T.word (v' ++ [a]) (leftLift T.σ (v' ++ [a]) ρ))
    (ep : SelWord.letters [t', t] = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
    (et' : SelWord.letters [t'] = T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)))
    (hpos : R.Agree (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
      (LiftedLetters.readsPosL readers [K.dual a, a] ℓR) (R.posOf [t', t]))
    (hl : ∀ x ∈ sv, M.isLine x.1) (hlt : M.isLine t.1) (hlt' : M.isLine t'.1)
    (sp : SelWord R) (esp : sp.letters = T.word p (leftLift T.σ (p ++ []) ρ * 1))
    (esp' : sp.letters = T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)))
    (b c c'' : Fin M.blocks) (ι : M.MIdx sp b c) (j : Fin (M.size b)) (o : M.UnitIdx)
    (hc'' : M.leftOf [t] c = some c'') (ht' : M.leftOf [t'] c'' = some c) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (p ++ []) ρ * 1) ρ (bendFrontE K a D')
        (bendFrontEL K a D' μ' ℓR k₀ g₁) 1 1) (sv ++ [t]) ev' c
        ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
          M.basisOfPair ⟨⟨sp, esp⟩, ⟨[], rfl⟩, b, c, c, ι, ⟨rfl⟩, j, ⟨0, hsize c⟩⟩⟩ o ⟨c, ⟨0, hsize c⟩⟩ =
      letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) [t', t] c *
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ))
          (leftLift T.σ [a] ρ) D' μ' 1 1) sv ev c''
          ⟨T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
              T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)),
            M.basisOfPair ⟨⟨sp, esp'⟩, ⟨[t'], et'⟩, b, c, c'', ι, M.lineIdx [t'] c c'' ht', j, ⟨0, hsize c''⟩⟩⟩
          o ⟨c'', ⟨0, hsize c''⟩⟩ := by
  have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  have h0 : M.leftOf ([] : SelWord R) c = some c := rfl
  have hpair : M.leftOf [t', t] c = some c := by
    change M.leftOf ([t'] ++ [t]) c = some c
    rw [MoritaLines.leftOf_append, hc'']; exact ht'
  have hl2 : ∀ x ∈ [t', t], M.isLine x.1 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlt'
    · exact hlt
  -- the value of the read cup on the unit: the constant of the cup times the line of the legs
  have hRC : T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ * 1) ρ (readCupE K a) (readCupEL K a ℓR) 1 1 =
      R.selAt laws (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) (R.posOf [t', t]) *
        datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) := by
    have hcR := hc.1.2.1
    rw [T.typedVal_comp hA _ ρ _ _ _ hcR 1 1, typedVal_readsOn hA hT ρ _ ℓR hcR.2.1, selAt_congr_agree _ hpos]
    congr 1
    exact typedVal_cupE K hA ρ a
  have hQl : R.TwistedBy laws 1 (datumCup (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_cupE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact typedVal_twistedBy_one hA _ ρ (K.cupE a) (cupEL K a) (Expr.top_couponCastLabel _ _ _ _)
      (K.nodeTwist_cup a ρ)
  have hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
      (datumCup (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_cupE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact T.typedVal_one_rightLin hA ρ (K.cupE a) (cupEL K a)
  have h₂ : T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ * 1) ρ (readCupE K a) (readCupEL K a ℓR) 1 1 *ᵥ
      M.basisVec hsize ⟨⟨[], rfl⟩, c, c, ⟨rfl⟩, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ =
      bendConst ML (datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) [] [t', t] rfl ep c c h0 hpair •
        M.basisVec hsize ⟨⟨[t', t], ep⟩, c, c, M.lineIdx [t', t] c c hpair, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ := by
    rw [hRC]
    exact (Matrix.mulVec_mulVec _ _ _).symm.trans (image_bendLine ML hQl hQr [] [t', t] rfl ep hl2 c c h0 hpair)
  have hκ : letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) [t', t] c =
      bendConst ML (datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) [] [t', t] rfl ep c c h0 hpair := by
    unfold letterCupConst
    rw [dif_pos ep, dif_pos hpair]
  rw [hκ]
  -- the composite: the read cup beside the port, then the disc `Δ'` beside the bent leg
  have hl₁ : leftLift T.σ (p ++ []) ρ * 1 = leftLift T.σ p (leftLift T.σ [K.dual a, a] ρ) := by
    rw [mul_one, K.leftLift_pair, List.append_nil]
  have hTI := T.typedVal_tensor_image (hreaders := hreaders) ML hA hT ρ (Expr.id p) (readCupE K a)
    (bendFrontEL K a D' μ' ℓR k₀ g₁).2.1 hc.1 1 1
  have h1 := typedVal_id_heq (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) (S := S) hA p
    (leftLift T.σ [K.dual a, a] ρ) _ hl₁
    (Expr.top (readCupE K a) (readCupEL K a ℓR) * act (nodeTwist T.σ [] [K.dual a, a] ρ) 1)
    (by rw [hact, mul_one]; rfl) (nodeTwist T.σ [] [K.dual a, a] ρ * 1) (by rw [K.nodeTwist_cup, mul_one])
  have himg := tensorImage_id_image ML (by rw [hl₁]) _ _ _ hTI h1 ⟨sp, esp⟩ ⟨[], rfl⟩ ⟨[t', t], ep⟩ b c c ι ⟨rfl⟩
    (M.lineIdx [t', t] c c hpair) j _ h₂
  rw [T.mrow_typedVal_comp ML hA _ ρ _ _ _ hc 1 1 _ ev' c]
  unfold MoritaLines.compP
  have hL : ∀ r : M.BasisIdx (T.word (p ++ [K.dual a, a]) (leftLift T.σ (p ++ [K.dual a, a]) ρ)),
      ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (p ++ []) ρ * 1) ρ
        (Expr.tensor (Expr.id p) (readCupE K a)) (bendFrontEL K a D' μ' ℓR k₀ g₁).2.1 1 1)
        ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
          M.basisOfPair ⟨⟨sp, esp⟩, ⟨[], rfl⟩, b, c, c, ι, ⟨rfl⟩, j, ⟨0, hsize c⟩⟩⟩
        ⟨T.word (p ++ [K.dual a, a]) (leftLift T.σ (p ++ [K.dual a, a]) ρ), r⟩ =
      bendConst ML (datumCup (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) [] [t', t] rfl ep c c h0 hpair *
        (if M.basisOfPair ⟨⟨sp, esp.trans (by rw [hl₁])⟩, ⟨[t', t], ep⟩, b, c, c, ι, M.lineIdx [t', t] c c hpair, j,
          ⟨0, hsize c⟩⟩ = (T.word_tensorOut p [K.dual a, a] ρ) ▸ r then 1 else 0) := by
    intro r
    unfold MultLines.lmatM
    rw [dif_pos (T.word_tensorIn p [] ρ 1).symm, dif_pos rfl]
    rw [basisRow_castWords' ML (T.word_tensorIn p [] ρ 1) (T.word_tensorOut p [K.dual a, a] ρ)]
    unfold MultLines.basisRow
    rw [himg, ML.basisCoef_smul, ML.basisCoef_basisVec]
  simp only [hL]
  rw [Finset.sum_eq_single ((T.word_tensorOut p [K.dual a, a] ρ).symm ▸
    M.basisOfPair ⟨⟨sp, esp.trans (by rw [hl₁])⟩, ⟨[t', t], ep⟩, b, c, c, ι, M.lineIdx [t', t] c c hpair, j,
      ⟨0, hsize c⟩⟩)]
  · rw [if_pos (cast_cast_basis _ _).symm]
    refine (congrArg (fun z => _ * z) (mul_one _)).trans ((mul_comm _ _).trans ?_)
    congr 1
    rw [pt_transport, mrow_typedVal_castIn ML]
    have hcG : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor D' (Expr.id [a]))
        (g₁, μ', (1 : R.Perms)) := (lcn_castIn _ _ _ ρ).mp hc.2.1
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ ((p ++ [K.dual a]) ++ [a]) ρ * 1)
      (by rw [mul_one, List.append_assoc]; rfl) rfl rfl]
    have hlt1 : ∀ x ∈ [t], M.isLine x.1 := by intro x hx; simp at hx; subst hx; exact hlt
    rw [T.mrow_typedVal_tensor ML hA hT ρ D' (Expr.id [a]) _ hcG 1 1 sv [t] ev et hl hlt1 ev' c c'' hc'']
    have hlt'1 : ∀ x ∈ [t'], M.isLine x.1 := by intro x hx; simp at hx; subst hx; exact hlt'
    have hw₁ : T.word (p ++ [K.dual a]) (leftLift T.σ (p ++ [K.dual a] ++ [a]) ρ * 1) =
        T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
          T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) := by
      rw [mul_one, leftLift_append T.σ (p ++ [K.dual a]) [a] ρ, T.word_tensorOut p [K.dual a] (leftLift T.σ [a] ρ),
        ← leftLift_append T.σ p [K.dual a]]
    have ez₁ : SelWord.letters (sp ++ [t']) =
        T.word (p ++ [K.dual a]) (leftLift T.σ (p ++ [K.dual a] ++ [a]) ρ * 1) := by
      rw [hw₁, SelWord.letters_append, esp', et']
    have et₁ : SelWord.letters [t] = T.word [a] (leftLift T.σ [a] ρ * 1) := by rw [mul_one]; exact et
    have hW : T.word p (leftLift T.σ p (leftLift T.σ [K.dual a, a] ρ)) ++
        T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) =
        T.word (p ++ [K.dual a]) (leftLift T.σ (p ++ [K.dual a] ++ [a]) ρ * 1) ++
          T.word [a] (leftLift T.σ [a] ρ * 1) := by
      rw [← T.word_tensorOut, ← T.word_tensorIn, List.append_assoc, mul_one]
      rfl
    have hpt : (⟨T.word p (leftLift T.σ p (leftLift T.σ [K.dual a, a] ρ)) ++
        T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ),
        M.basisOfPair ⟨⟨sp, esp.trans (by rw [hl₁])⟩, ⟨[t', t], ep⟩, b, c, c, ι, M.lineIdx [t', t] c c hpair, j,
          ⟨0, hsize c⟩⟩⟩ : Σ u : List (Fin R.letters), M.BasisIdx u) =
        ⟨T.word (p ++ [K.dual a]) (leftLift T.σ (p ++ [K.dual a] ++ [a]) ρ * 1) ++ T.word [a] (leftLift T.σ [a] ρ * 1),
          M.basisOfPair ⟨⟨sp ++ [t'], ez₁⟩, ⟨[t], et₁⟩, b, c'', c, M.midxAppend sp [t'] b c c'' ι
            (M.lineIdx [t'] c c'' ht'), M.lineIdx [t] c'' c hc'', j, ⟨0, hsize c⟩⟩⟩ := by
      unfold MoritaLines.basisOfPair
      refine pt_congr_full hW (List.append_assoc sp [t'] [t]).symm _ _ b c _ _ ?_ j _
      dsimp only
      have hli : M.lineIdx [t', t] c c hpair = M.midxAppend [t'] [t] c c'' c (M.lineIdx [t'] c c'' ht')
          (M.lineIdx [t] c'' c hc'') := M.lineIdx_append [t'] [t] hlt'1 hlt1 c c'' c hpair ht' hc''
      rw [hli]
      exact (midxAppend_assoc sp [t'] [t] b c c'' c ι _ _).symm
    rw [hpt]
    have hX₂ : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [a] ρ * 1) ρ (Expr.id (S := S) [a])
        (g₁, μ', (1 : R.Perms)).2.2 1 1) [t] et c =
        ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [a] (leftLift T.σ [a] ρ * 1)))
          (R.Reg × WordIdx R.letterDim (T.word [a] (leftLift T.σ [a] ρ * 1))) L.K) [t] et₁ c := by
      rw [mrow_typedVal_congr ML (lin' := leftLift T.σ [a] ρ) (mul_one _) rfl rfl]
      change ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [a] ρ) ρ (Expr.id (S := S) [a])
        (1 : R.Perms) 1 1) [t] et c = _
      rw [typedVal_id hA]
      exact mrow_one_congr ML (by rw [mul_one]) [t] et et₁ c
    rw [hX₂, tensP_one_right ML _ [t] et₁ c'' c ⟨sp ++ [t'], ez₁⟩ b hc'']
    rw [mrow_typedVal_congr ML (lin' := leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ))
      (by rw [mul_one, leftLift_append]) (h' := 1) (by rw [hact, mul_one]; rfl) (s' := 1)
      (by rw [nodeTwist_self, mul_one])]
    unfold MoritaLines.basisOfPair
    exact congrArg (fun P => ML.mrow _ sv ev c'' P o ⟨c'', ⟨0, hsize c''⟩⟩)
      (pt_congr_word hw₁ _ _ _ b c'' _ j _)
  · intro r _ hr
    rw [if_neg, mul_zero, mul_zero]
    intro h
    exact hr (eq_cast_symm_of _ r _ h)
  · intro h; exact absurd (Finset.mem_univ _) h

end Caps

section CapRows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (W : WordLines M) {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

omit ML in
/-- **The datum cap on the line of a selected word** is the genuine cap of the word applied to that line. -/
theorem datumCap_mulVec_line (w₀ : List (Fin R.letters)) (s : SelWord R) (e : s.letters = w₀)
    (hl : ∀ x ∈ s, M.isLine x.1) (c : Fin M.blocks) (h : M.leftOf s c = some c) :
    datumCap w₀ *ᵥ M.basisVec hsize ⟨⟨s, e⟩, c, c, M.lineIdx s c c h, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ =
      fun q => W.capVec 1 w₀ s e c c q.1 := by
  funext ⟨r, u⟩
  unfold datumCap WordLines.capVec
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  refine Finset.sum_congr rfl fun (y : WordIdx R.letterDim w₀) _ => ?_
  congr 1
  unfold MoritaLines.basisVec WordLines.castLine
  simp only
  rw [MultLines.mline_lineIdx W s hl c c h]

include hreaders in
/-- **The constant of the cap of a letter is not zero exactly when the genuine cap does not kill the line of its
legs**, at a station that the matching of the pair returns. -/
theorem letterCapConst_ne_zero_iff (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (s : SelWord R)
    (e : s.letters = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) (hl : ∀ x ∈ s, M.isLine x.1)
    (c : Fin M.blocks) :
    letterCapConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) s c ≠ 0 ↔
      M.leftOf s c = some c ∧ W.capVec 1 _ s e c c ≠ 0 := by
  unfold letterCapConst
  rw [dif_pos e]
  by_cases h : M.leftOf s c = some c
  · rw [dif_pos h]
    have hQl : R.TwistedBy laws 1 (datumCap (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
      rw [← typedVal_capE K (readers := readers) (hreaders := hreaders) hA ρ a]
      exact typedVal_twistedBy_one hA _ ρ (K.capE a) (capEL K a) (Expr.top_couponCastLabel _ _ _ _)
        (K.nodeTwist_cap a ρ)
    have hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word [K.dual a, a]
        (leftLift T.σ [K.dual a, a] ρ))) (wordPassage (R.refPassage laws) [])
        (datumCap (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
      rw [← typedVal_capE K (readers := readers) (hreaders := hreaders) hA ρ a]
      exact T.typedVal_one_rightLin hA ρ (K.capE a) (capEL K a)
    rw [bendConst_ne_zero_iff ML hQl hQr s [] e rfl (fun _ h => absurd h (by simp)) c c h rfl,
      datumCap_mulVec_line W _ s e hl c h]
    simp only [h, true_and]
    change (1 : Matrix _ _ L.K) *ᵥ _ ≠ 0 ↔ _
    rw [Matrix.one_mulVec]
    constructor
    · intro hne h0
      exact hne (funext fun q => by rw [h0]; rfl)
    · intro hne h0
      exact hne (funext fun r => congrFun h0 (r, ()))
  · rw [dif_neg h]
    simp [h]

omit ML W in
/-- **The typed pair word of a letter is the dual of its typed letter followed by it**, when the dual of a letter is
typed, at the lift after the letter, as the dual of the typed letter. -/
theorem pairWord_eq (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a)) (a : Fin n)
    (l : H) : T.word [K.dual a, a] l = R.revDual [T.lo (T.σ (K.dual a) * l) a] ++ [T.lo (T.σ (K.dual a) * l) a] := by
  have h := hdual (T.σ (K.dual a) * l) a
  rw [← mul_assoc, K.sigma_dual a, one_mul] at h
  change [T.lo l (K.dual a), T.lo (T.σ (K.dual a) * l) a] = [R.dual _, _]
  rw [h]

include hreaders in
/-- **The cap of a numbered letter is not zero on any summand** (Rule 3, after Rule 2): over a datum whose genuine
caps of letters have the rows of the turns (`CapVecRows`), the constant of the cap of a letter at the station `c` is
not zero exactly when the matching of the pair returns `c` and the two legs carry the same number, the right leg
having a summand on its left at `c`. -/
theorem letterCapConst_ne_zero_iff_diag (hA : TwistLaws R A act)
    (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a)) (ρ : H) (a : Fin n)
    (hCV : W.CapVecRows [T.lo (T.σ (K.dual a) * leftLift T.σ [K.dual a, a] ρ) a]) (s : SelWord R)
    (e : s.letters = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) (hl : ∀ x ∈ s, M.isLine x.1)
    (c : Fin M.blocks) :
    letterCapConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) s c ≠ 0 ↔
      M.leftOf s c = some c ∧ TurnDiag 1 (R.posOf s) ∧ (M.leftOf (s.drop 1) c).isSome := by
  rw [letterCapConst_ne_zero_iff ML W K (hreaders := hreaders) hA ρ a s e hl c]
  have key := hCV _ (pairWord_eq K hdual a _) s e hl c
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨h, key.mp ⟨c, h, hv⟩⟩
  · rintro ⟨h, hd⟩
    obtain ⟨b, hb, hv⟩ := key.mpr hd
    obtain rfl : b = c := Option.some.inj (hb.symm.trans h)
    exact ⟨h, hv⟩

include hreaders in
/-- **The constant of the pairing of a string is not zero on any summand** (Rule 3: "the pairing of a pure numbered
string with its dual at these numbers is not zero on any summand"): over a datum whose genuine caps of letters have the
rows of the turns and whose duals have the transposed lines, it is not zero exactly when the two legs of every letter
carry the same number, the right leg having a summand on its left at the summand at which the letter stands. -/
theorem capConst_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a))
    (hCV : ∀ Y, W.CapVecRows [Y]) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a)
    (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks)
    (e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) (hl : ∀ x ∈ sv, M.isLine x.1) :
    capConst ML K hreaders ρ U sv c ≠ 0 ↔
      ∀ x ∈ bendFactors K ρ U sv c, TurnDiag 1 (R.posOf x.2.1) ∧ (M.leftOf (x.2.1.drop 1) x.2.2).isSome := by
  rw [capConst_eq_prod ML K hreaders hA hT U ρ sv c e hl, Ne, List.prod_eq_zero_iff, List.mem_map]
  simp only [not_exists, not_and]
  constructor
  · intro h x hx
    have hne : letterCapConst ML x.1 x.2.1 x.2.2 ≠ 0 := h x hx
    obtain ⟨ρ', a, hx1, hx2, hxl⟩ := bendFactors_spec K U ρ sv c e hl x hx
    rw [hx1] at hne hx2
    exact ((letterCapConst_ne_zero_iff_diag ML W K (hreaders := hreaders) hA hdual ρ' a (hCV _) x.2.1 hx2 hxl
      x.2.2).mp hne).2
  · intro h x hx
    obtain ⟨ρ', a, hx1, hx2, hxl⟩ := bendFactors_spec K U ρ sv c e hl x hx
    obtain ⟨hd, hs⟩ := h x hx
    rw [hx1]
    rw [hx1] at hx2
    have hw := pairWord_eq K hdual a (leftLift T.σ [K.dual a, a] ρ')
    have hret := MoritaLines.leftOf_capTurn_of_dualLines hDL hdd [T.lo (T.σ (K.dual a) *
      leftLift T.σ [K.dual a, a] ρ') a] x.2.1 (hx2.trans hw) hd hxl x.2.2 hs
    exact (letterCapConst_ne_zero_iff_diag ML W K (hreaders := hreaders) hA hdual ρ' a (hCV _) x.2.1 hx2 hxl
      x.2.2).mpr ⟨hret, hd, hs⟩

omit ML W K in
/-- **The datum cup on the unit of `𝒩`** is the genuine cup of the word beside the first matrix unit of the block. -/
theorem datumCup_mulVec_unit (w₀ : List (Fin R.letters)) (c : Fin M.blocks) :
    datumCup w₀ *ᵥ M.basisVec hsize ⟨⟨[], rfl⟩, c, c, M.lineIdx [] c c rfl, ⟨0, hsize c⟩, ⟨0, hsize c⟩⟩ =
      fun p => M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ p.1 *
        cupRep (K := L.K) 1 (idxList R.letterDim w₀ p.2) [] := by
  funext ⟨r, y⟩
  unfold datumCup
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true, Fintype.univ_punit, Finset.sum_singleton]
  rw [mul_comm]
  rfl

include hreaders in
/-- **The cup of a numbered letter is not zero on any summand** (Rule 3): over a datum whose genuine cups of letters
have the rows of the turns (`CupVecRows`) and whose duals have the transposed lines, the constant of the cup of a
letter at the station `c` is not zero exactly when the two legs carry the same number, the right leg having a summand
on its left at `c`. -/
theorem letterCupConst_ne_zero_iff_diag (hA : TwistLaws R A act)
    (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a)) (hDL : M.DualLines)
    (hdd : ∀ a, R.dual (R.dual a) = a) (ρ : H) (a : Fin n)
    (hCV : M.CupVecRows [R.dual (T.lo (T.σ (K.dual a) * leftLift T.σ [K.dual a, a] ρ) a)]) (s : SelWord R)
    (e : s.letters = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) (hl : ∀ x ∈ s, M.isLine x.1)
    (c : Fin M.blocks) :
    letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) s c ≠ 0 ↔
      TurnDiag 1 (R.posOf s) ∧ (M.leftOf (s.drop 1) c).isSome := by
  have hw : T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) =
      [R.dual (T.lo (T.σ (K.dual a) * leftLift T.σ [K.dual a, a] ρ) a)] ++
        R.revDual [R.dual (T.lo (T.σ (K.dual a) * leftLift T.σ [K.dual a, a] ρ) a)] := by
    rw [pairWord_eq K hdual a]
    simp [RecordDatum.revDual, hdd]
  have key := hCV _ hw s e hl c
  have hQl : R.TwistedBy laws 1 (datumCup (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_cupE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact typedVal_twistedBy_one hA _ ρ (K.cupE a) (cupEL K a) (Expr.top_couponCastLabel _ _ _ _)
      (K.nodeTwist_cup a ρ)
  have hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)))
      (datumCup (L := L) (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))) := by
    rw [← typedVal_cupE K (readers := readers) (hreaders := hreaders) hA ρ a]
    exact T.typedVal_one_rightLin hA ρ (K.cupE a) (cupEL K a)
  have h0 : M.leftOf ([] : SelWord R) c = some c := rfl
  unfold letterCupConst
  rw [dif_pos e]
  constructor
  · intro hne
    by_cases h : M.leftOf s c = some c
    · rw [dif_pos h, bendConst_ne_zero_iff ML hQl hQr [] s rfl e hl c c h0 h, datumCup_mulVec_unit] at hne
      exact key.mp hne
    · rw [dif_neg h] at hne
      exact absurd rfl hne
  · intro hd
    have h := MoritaLines.leftOf_turn_of_dualLines hDL hdd _ s (e.trans hw) hd.1 hl c hd.2
    rw [dif_pos h, bendConst_ne_zero_iff ML hQl hQr [] s rfl e hl c c h0 h, datumCup_mulVec_unit]
    exact key.mpr hd

include hreaders in
/-- **The constant of the cup of a string is not zero on any summand** (Rule 3): over a datum whose genuine cups of
letters have the rows of the turns and whose duals have the transposed lines, it is not zero exactly when the two legs
of every letter carry the same number, the right leg having a summand on its left at the summand at which the letter
stands. -/
theorem cupConst_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a))
    (hCV : ∀ Y, M.CupVecRows [Y]) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a)
    (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks)
    (e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) (hl : ∀ x ∈ sv, M.isLine x.1) :
    cupConst ML K hreaders ρ U sv c ≠ 0 ↔
      ∀ x ∈ bendFactors K ρ U sv c, TurnDiag 1 (R.posOf x.2.1) ∧ (M.leftOf (x.2.1.drop 1) x.2.2).isSome := by
  rw [cupConst_eq_prod ML K hreaders hA hT U ρ sv c e hl, Ne, List.prod_eq_zero_iff, List.mem_map]
  simp only [not_exists, not_and]
  constructor
  · intro h x hx
    have hne : letterCupConst ML x.1 x.2.1 x.2.2 ≠ 0 := h x hx
    obtain ⟨ρ', a, hx1, hx2, hxl⟩ := bendFactors_spec K U ρ sv c e hl x hx
    rw [hx1] at hne hx2
    exact (letterCupConst_ne_zero_iff_diag ML K (hreaders := hreaders) hA hdual hDL hdd ρ' a (hCV _) x.2.1 hx2 hxl
      x.2.2).mp hne
  · intro h x hx
    obtain ⟨ρ', a, hx1, hx2, hxl⟩ := bendFactors_spec K U ρ sv c e hl x hx
    rw [hx1]
    rw [hx1] at hx2
    exact (letterCupConst_ne_zero_iff_diag ML K (hreaders := hreaders) hA hdual hDL hdd ρ' a (hCV _) x.2.1 hx2 hxl
      x.2.2).mpr (h x hx)

end CapRows

end SymPlGH.Paper.StepsDiscs
