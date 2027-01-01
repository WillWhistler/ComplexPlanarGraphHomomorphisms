module

public import SymPlGH.Paper.Section14RecordPlusValueOps
public import SymPlGH.Paper.Section14RecordTableInterface

/-!
# The pieces of the expansion denote values on strings of the datum

The datum of the expansion is read in `ℂ` through the complex embedding of its field (`PlusData.matC`; the value of a
plane expression is then the image of its value, `value_matC`). A compressed expression over a program **denotes** a
value `N` on strings of letters of the datum (`CDen`) when its expansion goes from the source of `N` to its target and
its entries are those of `N` at the index lists of the coordinates. The constructors denote the operations of the
values: a tensor product the tensor product (`cden_tensor`), a composition the composition (`cden_comp`), an identity
or a reader the identity (`cden_identity`, `cden_read`), a genuine cup or pairing the cup or the pairing of its word
(`cden_cup`, `cden_cap`), a coupon or a table coupon its entries (`cden_occ`, `cden_table`); and a denotation passes to
every value that agrees with it on the indices of its strings (`CDen.of_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record (WordIdx)
open scoped BigOperators Classical Kronecker

/-- **The function of a plane expression over the datum**: its entry at the coordinates with the given index lists,
zero at index lists of no coordinates. -/
def datumFun {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {L : Type} [CommRing L] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L) {u v : List (Fin n)} (e : OExpr S u v) :
    List ℕ → List ℕ → L := fun o i =>
  if h : (∃ y, idxList dim v y = o) ∧ ∃ x, idxList dim u x = i then
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e h.1.choose h.2.choose
  else 0

theorem mapRep_datumFun {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {L : Type} [CommRing L]
    (dim : Fin n → ℕ) (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L) {u v : List (Fin n)}
    (e : OExpr S u v) : MapRep dim mat e (datumFun dim mat e) := by
  intro y x
  have h : (∃ y', idxList dim v y' = idxList dim v y) ∧ ∃ x', idxList dim u x' = idxList dim u x := ⟨⟨y, rfl⟩, ⟨x, rfl⟩⟩
  unfold datumFun
  rw [dif_pos h, idxList_injective dim v h.1.choose_spec, idxList_injective dim u h.2.choose_spec]

variable (P : PlusData)

/-- **The datum read in `ℂ`.** -/
def PlusData.matC : ∀ k, Matrix (WordIdx P.R.letterDim (P.R.signature.output k)) (WordIdx P.R.letterDim (P.R.signature.input k)) ℂ :=
  fun k => (P.R.signatureMat k).map P.ι

variable {P}

theorem value_matC : ∀ {u v : List (Fin P.R.letters)} (e : OExpr P.R.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.matC e =
      (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat e).map P.ι
  | _, _, .coupon k => rfl
  | _, _, .id _ => by
      simp only [SymPlGH.Evaluation.Odd.Record.Expr.value]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  | _, _, .read _ => by
      simp only [SymPlGH.Evaluation.Odd.Record.Expr.value]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  | _, _, .comp f g => by
      simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, value_matC f, value_matC g, Matrix.map_mul]
  | _, _, .tensor f g => by
      simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, value_matC f, value_matC g]
      ext y x
      simp [Matrix.kroneckerMap_apply, map_mul]

/-- **A compressed expression denotes a value on strings of the datum.** -/
def CDen (pw : WordProgram) (c : CExpr P.R.signature) (N : NVal) : Prop :=
  WDenotes P.R.letterDim P.matC P.X pw c N.src N.tgt N.f

variable {pw : WordProgram} (dimE : ℕ → ℕ)

/-- The strings of the datum whose letters have the dimensions `dimE`. -/
abbrev DFits (P : PlusData) (W : Word) : Prop := Fits P.R.letterDim P.X.letterOf dimE W

variable {dimE}

theorem cden_tensor {c c' : CExpr P.R.signature} {x y : NVal} (hx : CDen pw c x) (hy : CDen pw c' y) :
    CDen pw (.tensor c c') (x.tensor y) := by
  have := wdenotes_tensor hx hy
  exact this.cast (by simp [NVal.tensor]) (by simp [NVal.tensor])

theorem cden_comp {c c' : CExpr P.R.signature} {x y : NVal} (hx : CDen pw c x) (hy : CDen pw c' y)
    (h : x.tgt = y.src) (fit : DFits dimE P x.tgt) : CDen pw (.comp c c') (NVal.comp dimE x y) := by
  have hy' : WDenotes P.R.letterDim P.matC P.X pw c' x.tgt y.tgt y.f := by rw [h]; exact hy
  refine Denotes.congr (wdenotes_comp hx hy' fit) fun o i => ?_
  show _ = (if x.tgt = y.src then _ else _)
  rw [ite_cond_eq_true _ _ (eq_true h)]

theorem cden_identity (p : ℕ × Bool) : CDen (P := P) pw (.identity p) (NVal.idOn (portWordAt pw p)) :=
  wdenotes_identity (dim := P.R.letterDim) (mat := P.matC) (X := P.X) (ws := pw) p

theorem cden_read (a : Letter) : CDen (P := P) pw (.read (P.X.letterOf a)) (NVal.idOn [a]) :=
  denotes_read (dim := P.R.letterDim) (mat := P.matC) (X := P.X) (ws := pw) (P.X.letterOf a)

theorem cden_cup (turns : GenuineTurns P.R.letterDim P.matC P.X dimE) (p : ℕ × Bool)
    (fit : DFits dimE P (portWordAt pw p)) : CDen (P := P) pw (.cup p) (NVal.cupOf (portWordAt pw p)) :=
  wdenotes_cup turns p fit

theorem cden_cap (turns : GenuineTurns P.R.letterDim P.matC P.X dimE) (p : ℕ × Bool)
    (fit : DFits dimE P (portWordAt pw p)) : CDen (P := P) pw (.cap p) (NVal.capOf (portWordAt pw p)) :=
  wdenotes_cap turns p fit

/-- The value of a coupon of the datum between two strings, read in `ℂ`. -/
def couponVal (k : Fin P.R.signature.coupons) (U V : Word) : NVal :=
  ⟨U, V, datumFun P.R.letterDim P.matC (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := P.R.signature) k)⟩

theorem cden_occ (k : Fin P.R.signature.coupons) (U V : Word) (hU : P.R.signature.input k = U.map P.X.letterOf)
    (hV : P.R.signature.output k = V.map P.X.letterOf) : CDen pw (.occ k) (couponVal k U V) :=
  (denotes_occ k (mapRep_datumFun _ _ _)).cast hU hV

/-- The value of a coupon of the table of the expansion between two strings, read in `ℂ` (zero where it has none). -/
def tableVal (l : ℕ) (U V : Word) : NVal :=
  ⟨U, V, match P.X.table l U V with
    | some e => datumFun P.R.letterDim P.matC e
    | none => fun _ _ => 0⟩

theorem cden_table (l : ℕ) (s t : ℕ × Bool) (h : (P.X.table l (portWordAt pw s) (portWordAt pw t)).isSome) :
    CDen (P := P) pw (.table l s t) (tableVal (P := P) l (portWordAt pw s) (portWordAt pw t)) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  have := denotes_table (dim := P.R.letterDim) (mat := P.matC) l s t he (mapRep_datumFun _ _ e)
  unfold CDen WDenotes tableVal
  simp only [he]
  exact this

theorem CDen.of_eqOn {c : CExpr P.R.signature} {x y : NVal} (h : CDen pw c x) (e : NVal.EqOn dimE x y)
    (fs : DFits dimE P x.src) (ft : DFits dimE P x.tgt) : CDen pw c y := by
  obtain ⟨es, et, ef⟩ := e
  have := WDenotes.congr_valid h fs ft (fun o i ho hi => ef o i ho hi)
  exact this.cast es et

/-- **A closed denotation is the value of the closed expansion.** -/
theorem CDen.closed {c : CExpr P.R.signature} {N : NVal} (h : CDen pw c N) (hs : N.src = []) (ht : N.tgt = []) :
    ∃ (E : OExpr P.R.signature [] []) (ps : List ℕ), CExpr.expandVars P.X pw c = some (⟨[], [], E⟩, ps) ∧
      P.ι (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E () ()) = N.f [] [] := by
  have h' : WDenotes P.R.letterDim P.matC P.X pw c [] [] N.f := h.cast hs ht
  obtain ⟨E, ps, hE, hv⟩ := WDenotes.closed h'
  refine ⟨E, ps, hE, ?_⟩
  rw [← hv, value_matC]
  rfl

end SymPlGH.Paper.Section14Record
