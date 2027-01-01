module

public import SymPlGH.Even.Direct.Compile.CompileAssembly
public import SymPlGH.Even.Direct.ReadCap

/-!
# The expansion of compressed expressions over a record datum

Lemmas 13.25 and 14.34 (the cups and
caps of letters). Over a record datum `R` (`RecordDatum`, coupon signature `R.signature`), a letter of
a word is read as a datum letter (`lo`, the dual letter read as the dual datum letter); the genuine
cup and cap of a letter are the cup and cap coupons of the signature (`letterCupOf`, `letterCapOf`).
When the datum's cups and caps are the identity pairing of the two indices (`CupsGenuine`,
`CapsGenuine`), the cups and caps of words nested from them are the genuine ones of `Expr.eval`
(`genuineTurns_datumExpansion`). The coupons of list `1` between two expanded words are given by
`table`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The cup coupon of a datum letter in the signature. -/
def datumCup (b : Fin R.letters) : Fin R.signature.coupons :=
  ⟨R.coupons + b.val,by simp only [RecordDatum.signature]; omega⟩

/-- The cap coupon of a datum letter in the signature. -/
def datumCap (b : Fin R.letters) : Fin R.signature.coupons :=
  ⟨R.coupons + R.letters + b.val,by simp only [RecordDatum.signature]; omega⟩

/-- The datum cup has no inputs. -/
theorem datumCup_input (b : Fin R.letters) : R.signature.input (datumCup R b) = [] := by
  simp [RecordDatum.signature, datumCup]

/-- The datum cup outputs `b` and its dual. -/
theorem datumCup_output (b : Fin R.letters) : R.signature.output (datumCup R b) = [b,R.dual b] := by
  simp [RecordDatum.signature, datumCup]

/-- The datum cap takes the dual of `b` and `b`. -/
theorem datumCap_input (b : Fin R.letters) : R.signature.input (datumCap R b) = [R.dual b,b] := by
  have : ¬R.coupons + R.letters + b.val < R.coupons := by omega
  have hb : (⟨R.coupons + R.letters + b.val - R.coupons - R.letters,by omega⟩ : Fin R.letters) = b := by
    ext; simp only; omega
  simp [RecordDatum.signature, datumCap, this, hb]

/-- The datum cap has no outputs. -/
theorem datumCap_output (b : Fin R.letters) : R.signature.output (datumCap R b) = [] := by
  have : ¬R.coupons + R.letters + b.val < R.coupons := by omega
  simp [RecordDatum.signature, datumCap, this]


/-- The cups of the datum are the identity pairing of their two indices. -/
def CupsGenuine : Prop :=
  ∀ (b : Fin R.letters) (x : Fin (R.letterDim b)) (y : Fin (R.letterDim (R.dual b))),
    R.cup b (x,(y,())) () = if x.val = y.val then 1 else 0

/-- The caps of the datum are the identity pairing of their two indices. -/
def CapsGenuine : Prop :=
  ∀ (b : Fin R.letters) (x : Fin (R.letterDim (R.dual b))) (y : Fin (R.letterDim b)),
    R.cap b () (x,(y,())) = if x.val = y.val then 1 else 0

/-- Casting a matrix keeps its entries on index lists. -/
theorem mapRep_cast {u u' v v' : List (Fin R.letters)} (eu : u = u') (ev : v = v')
    (p : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K =
      Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K)
    (M : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K) (G : List ℕ → List ℕ → L.K)
    (hM : ∀ y x, M y x = G (idxList R.letterDim v' y) (idxList R.letterDim u' x)) :
    ∀ y x, (Eq.mpr p M) y x = G (idxList R.letterDim v y) (idxList R.letterDim u x) := by
  subst eu ev
  exact hM

/-- The value of the datum cup coupon at a pair of indices is the cup representation of their index
    lists. -/
theorem mapRep_cupCoupon (genuine : CupsGenuine R) (b : Fin R.letters) :
    ∀ y x, SymPlGH.Evaluation.Odd.Record.Expr.value R.letterDim R.signatureMat
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)) y x =
        cupRep 1 (idxList R.letterDim _ y) (idxList R.letterDim _ x) := by
  have h1 : ¬(datumCup R b).val < R.coupons := by simp [datumCup]
  have h2 : (datumCup R b).val < R.coupons + R.letters := by simp [datumCup]
  have hb : (⟨(datumCup R b).val - R.coupons,by omega⟩ : Fin R.letters) = b := by
    ext; simp [datumCup]
  intro y x
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, RecordDatum.signatureMat, h1, h2, ↓reduceDIte]
  refine mapRep_cast R (datumCup_input R b) rfl _ _ (cupRep 1) ?_ y x
  intro y x
  refine mapRep_cast R rfl (by simp [RecordDatum.signature, datumCup]) _ _ (cupRep 1) ?_ y x
  intro y x
  obtain ⟨y0,y1,⟨⟩⟩ := y
  obtain ⟨⟩ := x
  show R.cup _ (y0,(y1,())) () = cupRep 1 [y0.val,y1.val] []
  rw [genuine]
  unfold cupRep
  by_cases h : y0.val = y1.val
  · simp [h]
  · simp [h, Ne.symm h]

/-- The value of the datum cap coupon at a pair of indices is the cap representation of their index
    lists. -/
theorem mapRep_capCoupon (genuine : CapsGenuine R) (b : Fin R.letters) :
    ∀ y x, SymPlGH.Evaluation.Odd.Record.Expr.value R.letterDim R.signatureMat
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap R b)) y x =
        capRep 1 (idxList R.letterDim _ y) (idxList R.letterDim _ x) := by
  have h1 : ¬(datumCap R b).val < R.coupons := by simp [datumCap]; omega
  have h2 : ¬(datumCap R b).val < R.coupons + R.letters := by simp [datumCap]
  intro y x
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, RecordDatum.signatureMat, h1, h2, ↓reduceDIte]
  have h3 : ¬R.coupons + R.letters + b.val < R.coupons := by omega
  refine mapRep_cast R (by simp [RecordDatum.signature, datumCap, h3]) rfl _ _ (capRep 1) ?_ y x
  intro y x
  refine mapRep_cast R rfl (by simp [RecordDatum.signature, datumCap, h3]) _ _ (capRep 1) ?_ y x
  intro y x
  obtain ⟨⟩ := y
  obtain ⟨x0,x1,⟨⟩⟩ := x
  show R.cap _ () (x0,(x1,())) = capRep 1 [] [x0.val,x1.val]
  rw [genuine]
  unfold capRep
  by_cases h : x0.val = x1.val
  · simp [h]
  · simp [h, Ne.symm h]

variable {R}

/-- The genuine cup of a letter: the cup coupon of its datum letter. -/
def letterCupOf (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    OExpr R.signature [] [lo a,lo (dualLetter a)] :=
  castTarget (by rw [datumCup_output, hdual]) (castSource (datumCup_input R (lo a))
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R (lo a))))

/-- The genuine cap of a letter: the cap coupon of its datum letter. -/
def letterCapOf (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    OExpr R.signature [lo (dualLetter a),lo a] [] :=
  castTarget (datumCap_output R (lo a)) (castSource (by rw [datumCap_input, hdual])
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap R (lo a))))

/-- **The expansion over the datum**: the letter map, the coupons of list `1` and the read cups and caps
of words nested from those of the letters. -/
def datumExpansion (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) :
    CompressedExpansion R.signature where
  letterOf := lo
  table := table
  cup w := some (readCup lo (letterCupOf lo hdual) w)
  cap w := some (readCap lo (letterCapOf lo hdual) w)

/-- The reading cup represents the same map as the word cup. -/
theorem mapRep_readCup {lo : Letter → Fin R.letters}
    {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]} {w : Word} {G : List ℕ → List ℕ → L.K}
    (h : MapRep R.letterDim R.signatureMat (wordCup lo letterCup w) G) :
    MapRep R.letterDim R.signatureMat (readCup lo letterCup w) G :=
  (mapRep_comp h (mapRep_readsOn _)).congr fun y x => lsum_delta_left _ y (fun m => G m (idxList R.letterDim _ x))

/-- The reading cap represents the same map as the word cap. -/
theorem mapRep_readCap {lo : Letter → Fin R.letters}
    {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []} {w : Word} {G : List ℕ → List ℕ → L.K}
    (h : MapRep R.letterDim R.signatureMat (wordCap lo letterCap w) G) :
    MapRep R.letterDim R.signatureMat (readCap lo letterCap w) G := by
  refine (mapRep_comp (mapRep_readsOn _) h).congr fun y x => ?_
  rw [← lsum_delta_left _ x (fun m => G (idxList R.letterDim _ y) m)]
  unfold lsum
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases e : idxList R.letterDim _ x = idxList R.letterDim _ m
  · rw [e]; simp
  · have e' : ¬ idxList R.letterDim _ m = idxList R.letterDim _ x := fun h => e h.symm
    simp [e, e']

end SymPlGH.Record.Direct
