module

public import SymPlGH.Decision.Compile.Bal.OddPal.Hadj
public import SymPlGH.Decision.Diagram.CarrierEnc

/-!
# The primitive states of the odd branch encoded through the carriers

Section 44 (the two carrier letters are `V = V_{L,1}` and `V^∨ = V_{L,-1}`, and each original letter is
encoded in `V^k`) with Section 43 (each letter is represented by an isometry `ι` into a word on an alphabet of
carriers with coordinate duals; the primitive states are the empty state and `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`,
the identities on the individual letters are among the primitives, and so is an adjoint or a rotation when it
can be one). A sort is encoded in `V^k` (`sortK`, `sortEW`) by its encoding slot (`iotaSlot`,
`sortEM`), a slot of the shape following the palette; soundness reads only the sizes of these slots and the
isometries `ι^* ι = 1`. The primitive maps of the sorts (`oddPrimMap`) are the replicated primitive states of the
palette, their adjoints and the identities of the sorts; the primitive states of the column form (`encPrims`) are
their bent encodings (`bendF` of `carConj`), on the dual carrier input followed by the carrier output.

* `odd_hgen`, `odd_hid`: the encoded palette states and the encoded identities of the sorts are literal expressions
  over the physical literals and the primitive states of the column form;
* `odd_litGen_carConj`: the transfer (`litGen_carConj`) at the sorts: every literal expression over the palette of
  the sorts is encoded into a literal expression of the column form;
* `odd_hadjC`: the adjoints of the primitive states are generated maps of the sweep Theorem 43.4;
* `ev_iotaTok`, `ev_cupTok`, `ev_bendTok`, `odd_leafRow`: the tokens of the leaf rows (`oddLeafD`) evaluate to the
  primitive states, and `odd_hleafD` places their encodings in the span of the columns (Section 43, the first test);
  `ev_oddPull`: the tokens of the pull back are `ι_{L,0} ⊗ ι_{L,0}`;
* `oddColSpan`: at a passing certificate in column form whose encoding slots are isometries of the sizes of their
  carrier words, the literal states over the palette at `V_{L,0} V_{L,0}`, encoded through the carriers, moved to
  `V^{2h}` and pulled back, lie in the tested span.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows SymPlGH.Decision.Branch
open SymPlGH.Decision.Run
open SymPlGH.Decision.RealTest (envOf)
open SymPlGH.Decision.Compile.Bal.OrdPal (LPh primsOn BaseP GenL fullOn letterOn cupL ofFMOn toFM_ofFMOn
  toFM_ofFMOn_of_boxed osize_real card_rep instColNumRep)
open SymPlGH.Decision.Compile.Bal.RowsCert SymPlGH.Decision.Compile.Bal.RowsEnc
open SymPlGH.Decision.Compile.Bal.RowsCoh SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Decision.Spaces.Pair (wmap)

variable (cc : CycCode) [NeZero cc.2.2.1]

local notation "q" => Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1)
local notation "wsC" => SymPlGH.Decision.Diagram.wsize (carNL cc)
local notation "wsO" => SymPlGH.Decision.Diagram.wsize (oddNL cc)

/-! ### The encodings of the sorts -/

/-- **The power of a sort** (for Lemma 15.6): `k ≡ u` on the left shore, `-k ≡ u` on the right shore. -/
def sortK (x : OddSort (2 ^ (cc.1 + 1))) : ℕ := sortKi (2 ^ (cc.1 + 1)) (sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val))

/-- **The carrier word of a sort**: `V^k`. -/
def sortEW : OddSort (2 ^ (cc.1 + 1)) ⊕ Empty → Word (Bool ⊕ Empty) :=
  Sum.elim (fun x => wT Sum.inl (List.replicate (sortK cc x) true)) fun e => e.elim

/-- **The encoding slot of a sort**: after the slots of the palette. -/
def iotaSlot (x : OddSort (2 ^ (cc.1 + 1))) : ℕ := (oddGensC cc).length + sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)

/-- **The encoding of a sort** at the shape: its encoding slot. -/
def sortEM (s : Shape) (A : ℕ → FM) : OddSort (2 ^ (cc.1 + 1)) ⊕ Empty → FM :=
  Sum.elim (fun x => s.mat A (iotaSlot cc x)) fun e => e.elim

/-- The number of carrier letters of the carrier word of a word of sorts. -/
def nK (X : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)) : ℕ := (wlistL (carWord (sortEW cc) X)).length

omit [NeZero cc.2.2.1] in
/-- The carrier word of a word of sorts has the carrier `V` at every position. -/
theorem wlistL_carWord : ∀ X : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty),
    wlistL (carWord (sortEW cc) X) = List.replicate (nK cc X) (Sum.inl true)
  | .empty => rfl
  | .letter (.inl x) => by
    show wlistL (wT Sum.inl (List.replicate (sortK cc x) true)) =
      List.replicate (wlistL (wT Sum.inl (List.replicate (sortK cc x) true))).length (Sum.inl true)
    rw [wlistL_wT', List.map_replicate, List.length_replicate]
  | .letter (.inr e) => e.elim
  | .tensor X Y => by
    show wlistL (carWord (sortEW cc) X) ++ wlistL (carWord (sortEW cc) Y) =
      List.replicate (wlistL (carWord (sortEW cc) X) ++ wlistL (carWord (sortEW cc) Y)).length (Sum.inl true)
    rw [wlistL_carWord X, wlistL_carWord Y, List.length_append, List.length_replicate, List.length_replicate,
      List.replicate_add]

/-- The size of the carrier word of a word of sorts. -/
theorem wsize_carWord : ∀ X : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty), wsC (carWord (sortEW cc) X) = q ^ nK cc X
  | .empty => rfl
  | .letter (.inl x) => by
    show wsC (wT Sum.inl (List.replicate (sortK cc x) true)) =
      q ^ (wlistL (wT Sum.inl (List.replicate (sortK cc x) true))).length
    rw [wsize_wT (fun _ => rfl), wlistL_wT', List.length_map]
  | .letter (.inr e) => e.elim
  | .tensor X Y => by
    show wsC (carWord (sortEW cc) X) * wsC (carWord (sortEW cc) Y) =
      q ^ (wlistL (carWord (sortEW cc) X) ++ wlistL (carWord (sortEW cc) Y)).length
    rw [wsize_carWord X, wsize_carWord Y, List.length_append, pow_add]
    rfl

omit [NeZero cc.2.2.1] in
/-- The length of the letter of sort `x` is the length of the sort. -/
theorem nK_letter (x : OddSort (2 ^ (cc.1 + 1))) : nK cc (.letter (sortO cc x)) = sortK cc x := by
  show (wlistL (wT Sum.inl (List.replicate (sortK cc x) true))).length = _
  rw [wlistL_wT', List.length_map, List.length_replicate]

/-! ### The primitive states of the column form -/

/-- **The primitive maps of the sorts** (Sections 43 and 44): the replicated primitive states of the palette, their
adjoints, and the identities of the sorts. -/
def oddPrimMap (X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)) (F : FM) : Prop :=
  OddBase cc (sortO cc) X Y F ∨
    (Y = .empty ∧ ∃ t, OddBase cc (sortO cc) Y X t ∧ F = fadj (wsO X) 1 t) ∨
    (∃ x, X = .letter (sortO cc x) ∧ Y = .letter (sortO cc x) ∧ F = fid q)

/-- **The primitive states of the column form** (Theorem 43.4, `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`): the bent encodings of the
primitive maps of the sorts, on the dual carrier input followed by the carrier output. -/
def encPrims (s : Shape) (A : ℕ → FM) (W : Word (Bool ⊕ Empty)) : Set FM :=
  {σ | ∃ X Y F, oddPrimMap cc X Y F ∧
    W = wT Sum.inl (List.replicate (nK cc X) false ++ List.replicate (nK cc Y) true) ∧
    σ = bendF (Fin (repDeg cc) → Fin cc.2.2.1) (nK cc X) (nK cc Y)
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y F)}

/-! ### The facts of the transfer -/

section Transfer

variable {s : Shape} {A : ℕ → FM} {lay : ColsLayout} {Lz : List ℝ}

/-- The encodings of the sorts are boxed when their slots have the sizes of their words. -/
theorem odd_hbox (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q) :
    ∀ a, Boxed (wsC (sortEW cc a)) (oddNL cc a) (sortEM cc s A a)
  | .inl x => by
    have h := boxed_mat (s := s) (A := A) (iotaSlot cc x)
    rw [(hsz x).1, (hsz x).2] at h
    show Boxed (wsC (wT Sum.inl (List.replicate (sortK cc x) true))) q (s.mat A (iotaSlot cc x))
    rw [wsize_wT (fun _ => rfl), List.length_replicate]
    exact h
  | .inr e => e.elim

/-- The encodings of the sorts are isometries. -/
theorem odd_hiso (hio : ∀ x, fmul q (q ^ sortK cc x) q (fadj (q ^ sortK cc x) q (s.mat A (iotaSlot cc x)))
      (s.mat A (iotaSlot cc x)) = fid q) :
    ∀ a, fmul (oddNL cc a) (wsC (sortEW cc a)) (oddNL cc a) (fadj (wsC (sortEW cc a)) (oddNL cc a)
      (sortEM cc s A a)) (sortEM cc s A a) = fid (oddNL cc a)
  | .inl x => by
    show fmul q (wsC (wT Sum.inl (List.replicate (sortK cc x) true))) q
      (fadj (wsC (wT Sum.inl (List.replicate (sortK cc x) true))) q (s.mat A (iotaSlot cc x)))
      (s.mat A (iotaSlot cc x)) = fid q
    rw [wsize_wT (fun _ => rfl), List.length_replicate]
    exact hio x
  | .inr e => e.elim

variable (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
  (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) (hgens : gensOKC s lay = true)
  (hcups : oddCupsOK cc lay = true)
include hp hL hz hgens hcups

/-- **The carrier cups are physical literal states**: the adjoints of the physical caps. -/
theorem odd_hcupPh (b : Bool) :
    LitF (carNL cc) (PhysBaseW s A lay (carNL cc) carIota) .empty (wT Sum.inl [!b, b]) 0 2
      fun y _ => pairD (fun _ : Fin (repDeg cc) → Fin cc.2.2.1 => (1 : ℂ)) y := by
  have hcap := odd_hcapC cc hp hL hz hgens hcups (Sum.inl b)
  unfold LPh at hcap
  have hq1 : SymPlGH.Decision.Diagram.wsize (carNL cc) (Word.letter (Sum.inl b : Bool ⊕ Empty)) =
      Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ 1 := (pow_one _).symm
  have hq1' : SymPlGH.Decision.Diagram.wsize (carNL cc) (Word.letter (Sum.inl (!b) : Bool ⊕ Empty)) =
      Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ 1 := (pow_one _).symm
  have e : toFM ((carDu cc).cap (Sum.inl b)) =
      fadj (Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ 2) (Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ 0)
        (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (cupL fun _ => (1 : ℂ))) := by
    show toFM (ofFMOn _ : real (letterOn (Bool ⊕ Empty) (carNL cc))
        (.tensor (.letter ((carDu cc).dual (Sum.inl b))) (.letter (Sum.inl b))) ⟶
      real (letterOn (Bool ⊕ Empty) (carNL cc)) .empty) = _
    rw [toFM_ofFMOn_of_boxed]
    rw [osize_real, osize_real]
    simp only [SymPlGH.Decision.Diagram.wsize]
    exact (boxed_fadj _ _ _).mono (by simp) (by simp [sq])
  have hc : LitF (carNL cc) (PhysBaseW s A lay (carNL cc) carIota)
      (.tensor (.letter (Sum.inl (!b))) (.letter (Sum.inl b))) .empty 2 0
      fun y (x : List (Fin (repDeg cc) → Fin cc.2.2.1)) => star (cupL (fun _ => (1 : ℂ)) x y) := by
    refine ⟨by simp [SymPlGH.Decision.Diagram.wsize, sq], rfl, ?_⟩
    rw [← fadj_flat, ← e]
    exact hcap
  have hcup := hc.adjoint.congr (T' := fun y _ => pairD (fun _ : Fin (repDeg cc) → Fin cc.2.2.1 => (1 : ℂ)) y)
    fun y x _ _ => by
      rw [star_star]
      rcases y with _ | ⟨c, _ | ⟨d, _ | _⟩⟩ <;> rfl
  have hr := (LitF.runitor (base := PhysBaseW s A lay (carNL cc) carIota)
    (Col := Fin (repDeg cc) → Fin cc.2.2.1) hq1).adjoint
  have hmap := (LitF.id (base := PhysBaseW s A lay (carNL cc) carIota) hq1').tensor
    (hr.congr (T' := deltaL) fun y x _ _ => star_deltaL x y)
  have hmap' := hmap.congr (T' := deltaL) fun y x _ _ => deltaL_split 1 y x
  exact litF_comp_delta (litF_cast hcup rfl rfl) (litF_cast hmap' rfl rfl) rfl

/-- The carrier cups as literal states over the physical literals and any primitive states. -/
theorem odd_hcupL (primL : Word (Bool ⊕ Empty) → Set FM) (b : Bool) :
    LitF (carNL cc) (BaseP (PhysBaseW s A lay (carNL cc) carIota) primL) .empty (wT Sum.inl [!b, b]) 0 2
      fun y _ => pairD (fun _ : Fin (repDeg cc) → Fin cc.2.2.1 => (1 : ℂ)) y := by
  obtain ⟨h1, h2, h3⟩ := odd_hcupPh cc hp hL hz hgens hcups b
  exact ⟨h1, h2, litGen_mono (fun _ _ _ h => Or.inl h) h3⟩

omit hp hL hz hgens hcups in
/-- The encoded maps between words of sorts are boxed in the sizes of their carrier words. -/
theorem boxed_oddConj (X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)) (t : FM) :
    Boxed (q ^ nK cc Y) (q ^ nK cc X) (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y t) := by
  have h : Boxed (wsC (carWord (sortEW cc) Y)) (wsC (carWord (sortEW cc) X))
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y t) := boxed_fmul _ _ _ _ _
  rw [wsize_carWord, wsize_carWord] at h
  exact h

omit hp hL hz hgens hcups in
/-- **The encoded palette states are primitive states of the column form** (Theorem 43.4, the primitive states `ι_Y p`),
moved to the carrier word of their sorts by a coherence map. -/
theorem odd_hgen {basePh : Word (Bool ⊕ Empty) → Word (Bool ⊕ Empty) → FM → Prop} :
    ∀ X Y t, OddBase cc (sortO cc) X Y t →
      LitGen (carNL cc) (BaseP basePh (encPrims cc s A)) (carWord (sortEW cc) X) (carWord (sortEW cc) Y)
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y t) := by
  intro X Y t hb
  have hX : X = .empty := hb.1
  subst hX
  have hFb : Boxed (q ^ nK cc Y) 1 (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty Y t) :=
    boxed_oddConj cc .empty Y t
  have hmem : carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty Y t ∈
      encPrims cc s A (wT Sum.inl (List.replicate (nK cc Y) true)) :=
    ⟨.empty, Y, t, Or.inl hb, rfl, (bendF_zero hFb).symm⟩
  have h1 : LitGen (carNL cc) (BaseP basePh (encPrims cc s A)) .empty (wT Sum.inl (List.replicate (nK cc Y) true))
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty Y t) :=
    LitGen.base (Or.inr ⟨rfl, hmem⟩)
  have co : Coh (carNL cc) (BaseP basePh (encPrims cc s A)) (wT Sum.inl (List.replicate (nK cc Y) true))
      (carWord (sortEW cc) Y) :=
    coh_of_wlistL (by rw [wlistL_wT', wlistL_carWord, List.map_replicate])
  have h2 := LitGen.comp h1 co.2
  have e : fmul (wsC (carWord (sortEW cc) Y)) (wsC (wT Sum.inl (List.replicate (nK cc Y) true)))
      (wsC .empty) (fid (wsC (wT Sum.inl (List.replicate (nK cc Y) true))))
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty Y t) =
      carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty Y t := by
    rw [co.1, wsize_carWord]
    exact fmul_fid_left hFb
  rw [e] at h2
  exact h2

/-- **The encoded identities of the sorts are literal expressions of the column form**: the bent encoded identity,
a primitive state, unbent by the carrier cups (Section 43; the identities on the individual letters are
among the primitives). -/
theorem odd_hid : ∀ a, LitGen (carNL cc) (BaseP (PhysBaseW s A lay (carNL cc) carIota) (encPrims cc s A))
    (sortEW cc a) (sortEW cc a)
    (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (.letter a) (.letter a) (fid (oddNL cc a)))
  | .inl x => by
    have hF := boxed_oddConj (s := s) (A := A) cc (.letter (sortO cc x)) (.letter (sortO cc x)) (fid q)
    rw [nK_letter] at hF
    have hmem : bendF (Fin (repDeg cc) → Fin cc.2.2.1) (List.replicate (sortK cc x) true).length
        (List.replicate (sortK cc x) true).length
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (.letter (sortO cc x)) (.letter (sortO cc x))
          (fid q)) ∈ encPrims cc s A (wT Sum.inl (((List.replicate (sortK cc x) true).map (!·)).reverse ++
            List.replicate (sortK cc x) true)) :=
      ⟨.letter (sortO cc x), .letter (sortO cc x), fid q, by right; right; exact ⟨x, rfl, rfl, rfl⟩,
        by simp [nK_letter], by simp [nK_letter]⟩
    have h : LitGen (carNL cc) (BaseP (PhysBaseW s A lay (carNL cc) carIota) (encPrims cc s A)) .empty
        (wT Sum.inl (((List.replicate (sortK cc x) true).map (!·)).reverse ++ List.replicate (sortK cc x) true))
        (bendF (Fin (repDeg cc) → Fin cc.2.2.1) (List.replicate (sortK cc x) true).length
          (List.replicate (sortK cc x) true).length
          (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (.letter (sortO cc x)) (.letter (sortO cc x))
            (fid q))) :=
      LitGen.base (Or.inr ⟨rfl, hmem⟩)
    exact litGen_of_bendF (fun _ => rfl) (!·) Bool.not_not (odd_hcupL cc hp hL hz hgens hcups _)
      (List.replicate (sortK cc x) true) (List.replicate (sortK cc x) true) (by simpa using hF) h
  | .inr e => e.elim

/-- **The transfer at the sorts** (Sections 43 and 44): every literal expression over the palette of the sorts is
encoded through the carriers into a literal expression over the physical literals and the primitive states of the
column form, when the encoding slots are isometries of the sizes of the words of their sorts. -/
theorem odd_litGen_carConj (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q)
    (hio : ∀ x, fmul q (q ^ sortK cc x) q (fadj (q ^ sortK cc x) q (s.mat A (iotaSlot cc x)))
      (s.mat A (iotaSlot cc x)) = fid q)
    {X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)} {t : FM} (ht : LitGen (oddNL cc) (OddBase cc (sortO cc)) X Y t) :
    LitGen (carNL cc) (BaseP (PhysBaseW s A lay (carNL cc) carIota) (encPrims cc s A))
      (carWord (sortEW cc) X) (carWord (sortEW cc) Y)
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y t) :=
  litGen_carConj (odd_hbox cc hsz) (odd_hiso cc hio) (odd_hid cc hp hL hz hgens hcups) (odd_hgen cc) ht

end Transfer

/-! ### The adjoints of the primitive states of the column form -/

section Adj

variable {s : Shape} {A : ℕ → FM} {lay : ColsLayout} {Lz : List ℝ}

/-- **The primitive maps of the sorts are closed under adjoints.** -/
theorem oddPrimMap_adj {X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)} {F : FM} (h : oddPrimMap cc X Y F) :
    oddPrimMap cc Y X (fadj (wsO Y) (wsO X) F) := by
  rcases h with hb | ⟨hY, t, hb, rfl⟩ | ⟨x, rfl, rfl, rfl⟩
  · have hX : X = .empty := hb.1
    subst hX
    exact Or.inr (Or.inl ⟨rfl, F, hb, rfl⟩)
  · subst hY
    have hbt : Boxed (wsO X) 1 t := by
      obtain ⟨-, g, -, rfl, rfl⟩ := hb
      rw [wsize_wT (fun _ => rfl), OGen.length_zsorts]
      exact (boxed_flat _ _ _).mono rfl (pow_zero _)
    refine Or.inl ?_
    show OddBase cc (sortO cc) .empty X (fadj 1 (wsO X) (fadj (wsO X) 1 t))
    rw [fadj_fadj hbt]
    exact hb
  · exact Or.inr (Or.inr ⟨x, rfl, rfl, fadj_fid _⟩)

/-- The primitive states of the column form are boxed. -/
theorem encPrims_boxed : ∀ W, ∀ σ ∈ encPrims cc s A W, Boxed (wsC W) 1 σ := by
  rintro W σ ⟨X, Y, F, -, rfl, rfl⟩
  rw [wsize_wT (fun _ => rfl), List.length_append, List.length_replicate, List.length_replicate]
  unfold bendF
  exact (boxed_flat _ _ _).mono rfl (pow_zero _)

variable (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
  (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) (hgens : gensOKC s lay = true)
  (hcups : oddCupsOK cc lay = true)
include hp hL hz hgens hcups

/-- **The adjoints of the primitive states of the column form are generated maps of the sweep** (Theorem 43.4): the bent
encoding of the adjoint primitive map, closed by the nested carrier caps. -/
theorem odd_hadjC (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q) :
    ∀ W, ∀ σ ∈ encPrims cc s A W, GenL (carNL cc) (LPh (carNL cc) (PhysBaseW s A lay (carNL cc) carIota))
      (primsOn (carNL cc) (encPrims cc s A)) W .empty (fadj (wsC W) 1 σ) := by
  rintro W σ ⟨X, Y, F, hF, rfl, rfl⟩
  have hX := boxed_carIso (odd_hbox (A := A) cc hsz) X
  have h' : bendF (Fin (repDeg cc) → Fin cc.2.2.1) (List.replicate (nK cc Y) true).length
      (List.replicate (nK cc X) true).length
      (fadj (q ^ (List.replicate (nK cc Y) true).length) (q ^ (List.replicate (nK cc X) true).length)
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y F)) ∈
      encPrims cc s A (wT Sum.inl (((List.replicate (nK cc Y) true).map (!·)).reverse ++
        List.replicate (nK cc X) true)) := by
    refine ⟨Y, X, fadj (wsO Y) (wsO X) F, oddPrimMap_adj cc hF, by simp, ?_⟩
    simp only [List.length_replicate]
    rw [← carConj_adj hX, wsize_carWord, wsize_carWord]
  have key := genL_adj_bendF (fun _ => rfl) (!·) Bool.not_not (odd_hcupPh cc hp hL hz hgens hcups)
    (encPrims cc s A) (List.replicate (nK cc X) true) (List.replicate (nK cc Y) true) h'
  simpa using key

end Adj

/-! ### The tokens of the leaves and of the pull back -/

section Tokens

open SymPlGH.Decision.Compile.Bal.RowsTok

variable {s : Shape} {A : ℕ → FM} {Lz : List ℝ}

local notation "ev" => Ev (s.mat A) s.rows s.cols

/-- The colours of the replica, as the tokens count them. -/
theorem repCard_eq : cc.2.2.1 ^ repDeg cc = q := (card_rep _ _).symm

/-- The empty word has no reference letters. -/
theorem nK_empty : nK cc .empty = 0 := rfl

/-- The number of reference letters of a tensor word is the sum for the factors. -/
theorem nK_tensor (X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)) :
    nK cc (.tensor X Y) = nK cc X + nK cc Y := by
  unfold nK
  simp only [carWord, wlistL, List.length_append]

/-- The number of carrier letters of the word of a list of sorts. -/
theorem nK_wT : ∀ zs : List (OddSort (2 ^ (cc.1 + 1))),
    nK cc (wT (sortO cc) zs) = nKs (2 ^ (cc.1 + 1)) (zs.map fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val))
  | [] => rfl
  | x :: zs => by
    rw [List.map_cons]
    show nK cc (.tensor (.letter (sortO cc x)) (wT (sortO cc) zs)) =
      sortKi (2 ^ (cc.1 + 1)) (sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) +
        nKs (2 ^ (cc.1 + 1)) (zs.map fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val))
    rw [nK_tensor, nK_letter, nK_wT zs]
    rfl

/-- The sort index zero has `h` reference letters. -/
theorem sortKi_zero (h : ℕ) : sortKi h 0 = h := by
  unfold sortKi
  split_ifs <;> omega

/-- The word of `V_{L,0} V_{L,0}` has `2h` carrier letters. -/
theorem nK_eS : nK cc (wT (sortO cc) [eS, eS]) = 2 * 2 ^ (cc.1 + 1) := by
  rw [nK_wT]
  simp only [List.map_cons, List.map_nil, eS, sortIdx, ZMod.val_zero, Bool.cond_false, Nat.add_zero, nKs,
    List.foldr_cons, List.foldr_nil, sortKi_zero]
  omega

/-- The size of the carrier word of a sort. -/
theorem wsC_sortEW (x : OddSort (2 ^ (cc.1 + 1))) : wsC (sortEW cc (Sum.inl x)) = q ^ sortK cc x := by
  show wsC (wT Sum.inl (List.replicate (sortK cc x) true)) = _
  rw [wsize_wT (fun _ => rfl), List.length_replicate]

/-- **The slot of the carrier cup on `V^∨ V`**, the palette cup of `V_{L,-1}` at the index `h - 1`, reads as the
coordinate cup. -/
theorem cupSlot (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) :
    s.rows (2 ^ (cc.1 + 1) - 1) = q ^ (1 + 0 + 1) ∧ s.cols (2 ^ (cc.1 + 1) - 1) = q ^ 0 ∧
      s.mat A (2 ^ (cc.1 + 1) - 1) =
        flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (1 + 0 + 1) 0 fun y _ => pairD (fun _ => (1 : ℂ)) y := by
  have h2 : 2 ≤ 2 ^ (cc.1 + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (cc.1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu : 2 ^ (cc.1 + 1) - 1 < 2 ^ (cc.1 + 1) := by omega
  have hk : 2 ^ (cc.1 + 1) - 1 < (oddGens cc).length :=
    lt_of_lt_of_le (by omega : 2 ^ (cc.1 + 1) - 1 < 2 * 2 ^ (cc.1 + 1)) (two_mul_le_length cc)
  have hval : (((2 ^ (cc.1 + 1) - 1 : ℕ) : ZMod (2 ^ (cc.1 + 1)))).val = 2 ^ (cc.1 + 1) - 1 :=
    ZMod.val_cast_of_lt hu
  have e : genAt cc (2 ^ (cc.1 + 1) - 1) = (0, false, 2 ^ (cc.1 + 1) - 1, 0, []) := by
    have := genAt_cup cc (false, ((2 ^ (cc.1 + 1) - 1 : ℕ) : ZMod (2 ^ (cc.1 + 1))))
    rw [hval] at this
    simpa [sortIdx] using this
  have hg : (oddGens cc)[2 ^ (cc.1 + 1) - 1] = .cup false (2 ^ (cc.1 + 1) - 1) := by
    rw [getElem_oddGens cc hk, e]; rfl
  obtain ⟨hr, hc, hm⟩ := odd_pal_mat cc hp hL hz hk
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, hg]; rfl
  · rw [hc, pow_zero]
  · rw [hm, hg]
    show flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0
        (fun ys _ => ogState cc (repDeg cc) (.cup false (2 ^ (cc.1 + 1) - 1)) ys) =
      flat 2 0 fun y _ => pairD (fun _ => (1 : ℂ)) y
    refine flat_congr fun y _ hy _ => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
      match y, hy with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    exact ogState_cup cc (repDeg cc) false _ a b

/-- **The tokens of the nested carrier cup** (`cupTok`) evaluate to the bent identity. -/
theorem ev_cupTok {c : ℕ} (hc : s.rows c = q ^ (1 + 0 + 1) ∧ s.cols c = q ^ 0 ∧
      s.mat A c = flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (1 + 0 + 1) 0 fun y _ => pairD (fun _ => (1 : ℂ)) y) :
    ∀ n, ev (cupTok q c n) (q ^ (n + n), q ^ 0, bendF (Fin (repDeg cc) → Fin cc.2.2.1) n n (fid (q ^ n)))
  | 0 => by
    have hb : Boxed (q ^ 0) 1 (fid (q ^ 0)) := (boxed_fid _).mono rfl (pow_zero _)
    refine ev_congr (ev_id 1 0) ?_
    rw [bendF_zero hb]
    simp
  | n + 1 => by
    have I1 : ev [(1, q, 0)] (q ^ 1, q ^ 1, fid (q ^ 1)) := ev_congr (ev_id q 0) (by rw [pow_one])
    have E1 := ev_sizes (ev_kron I1 (ev_cupTok hc n) 0 0) (pow_add q 1 (n + n)).symm (pow_add q 1 0).symm
    have E2 := ev_sizes (ev_kron E1 I1 0 0) (pow_add q (1 + (n + n)) 1).symm (pow_add q (1 + 0) 1).symm
    have E3 : ev [(0, c, 0)] (q ^ (1 + 0 + 1), q ^ 0,
        flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (1 + 0 + 1) 0 fun y _ => pairD (fun _ => (1 : ℂ)) y) :=
      ev_congr (ev_mat c 0) (by rw [hc.1, hc.2.1, hc.2.2])
    have E4 := ev_mul E2 E3 0 0
    rw [bendF_fid_succ] at E4
    have e : cupTok q c (n + 1) =
        [(1, q, 0)] ++ cupTok q c n ++ [(3, 0, 0)] ++ [(1, q, 0)] ++ [(3, 0, 0)] ++ [(0, c, 0)] ++ [(2, 0, 0)] := by
      simp [cupTok, OrdPal.nestTok]
    rw [e]
    exact ev_sizes E4 (by rw [show 1 + (n + n) + 1 = n + 1 + (n + 1) by omega]) rfl

/-- **The tokens of a bent map** (`bendTok`) evaluate to its bent state. -/
theorem ev_bendTok {c : ℕ} (hc : s.rows c = q ^ (1 + 0 + 1) ∧ s.cols c = q ^ 0 ∧
      s.mat A c = flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (1 + 0 + 1) 0 fun y _ => pairD (fun _ => (1 : ℂ)) y)
    {n m : ℕ} {f : List MTok} {F : FM} (hf : ev f (q ^ m, q ^ n, F)) (hF : Boxed (q ^ m) (q ^ n) F) :
    ev (bendTok q c n f) (q ^ (n + m), q ^ 0, bendF (Fin (repDeg cc) → Fin cc.2.2.1) n m F) := by
  have E1 := ev_sizes (ev_kron (ev_id (q ^ n) 0) hf 0 0) (pow_add q n m).symm (pow_add q n n).symm
  have E2 := ev_mul E1 (ev_cupTok cc hc n) 0 0
  rw [bendF_eq_mul hF] at E2
  exact E2

/-- **The tokens of the encoding of a list of sorts** (`iotaTok`) evaluate to the tensor isometry of its word. -/
theorem ev_iotaTok (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q) :
    ∀ zs : List (OddSort (2 ^ (cc.1 + 1))),
      ev (iotaTok (oddGensC cc).length (zs.map fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)))
        (wsC (carWord (sortEW cc) (wT (sortO cc) zs)), wsO (wT (sortO cc) zs),
          carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (wT (sortO cc) zs))
  | [] => ev_id 1 0
  | x :: zs => by
    have E0 : ev [(0, iotaSlot cc x, 0)] (wsC (sortEW cc (Sum.inl x)), q, s.mat A (iotaSlot cc x)) :=
      ev_sizes (ev_mat _ 0) ((hsz x).1.trans (wsC_sortEW cc x).symm) (hsz x).2
    exact ev_kron E0 (ev_iotaTok hsz zs) 0 0

/-- The encoded map from the empty word: the tensor isometry applied to the state. -/
theorem carConj_empty {Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)} {F : FM} (hF : Boxed (wsO Y) 1 F) :
    carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty Y F =
      fmul (wsC (carWord (sortEW cc) Y)) (wsO Y) 1 (carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) Y)
        F := by
  show fmul _ _ 1 _ (fmul (wsO Y) 1 1 F (fadj 1 1 (fid 1))) = _
  rw [fadj_fid, fmul_fid_right hF]

/-- The encoded map to the empty word: the effect followed by the adjoint tensor isometry. -/
theorem carConj_toEmpty (X : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)) (F : FM) :
    carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X .empty F =
      fmul 1 (wsO X) (wsC (carWord (sortEW cc) X)) F
        (fadj (wsC (carWord (sortEW cc) X)) (wsO X) (carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X)) := by
  unfold carConj
  exact fmul_fid_left (boxed_fmul _ _ _ _ _)

/-- The encoded identity of a sort: the projector `ι ι^*` of its encoding slot. -/
theorem carConj_fid_letter (x : OddSort (2 ^ (cc.1 + 1))) :
    carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (.letter (sortO cc x)) (.letter (sortO cc x)) (fid q) =
      fmul (q ^ sortK cc x) q (q ^ sortK cc x) (s.mat A (iotaSlot cc x))
        (fadj (q ^ sortK cc x) q (s.mat A (iotaSlot cc x))) := by
  show fmul (wsC (sortEW cc (Sum.inl x))) q (wsC (sortEW cc (Sum.inl x))) (s.mat A (iotaSlot cc x))
    (fmul q q (wsC (sortEW cc (Sum.inl x))) (fid q)
      (fadj (wsC (sortEW cc (Sum.inl x))) q (s.mat A (iotaSlot cc x)))) = _
  rw [wsC_sortEW, fmul_fid_left (boxed_fadj _ _ _)]

/-- **A leaf of the column form for a primitive map** `F : X → Y` (`oddLeafD`): a listed leaf row whose literal word
is the word `(V^∨)^{|X|} V^{|Y|}` of the bent state and whose tokens evaluate to the bent encoded map. -/
def OddLeaf (s : Shape) (A : ℕ → FM) (X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)) (F : FM) : Prop :=
  ∃ kw ∈ oddLeafD cc,
    kw.2 = (wlistL (wT Sum.inl (List.replicate (nK cc X) false ++ List.replicate (nK cc Y) true))).map carIota ∧
    Ev (s.mat A) s.rows s.cols kw.1
      (wsC (wT Sum.inl (List.replicate (nK cc X) false ++ List.replicate (nK cc Y) true)), 1,
        bendF (Fin (repDeg cc) → Fin cc.2.2.1) (nK cc X) (nK cc Y)
          (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X Y F))

/-- The literal letters of the word of a bent state. -/
theorem carIota_wT (a b : ℕ) :
    (wlistL (wT Sum.inl (List.replicate a false ++ List.replicate b true))).map carIota =
      List.replicate a 1 ++ List.replicate b 0 := by
  rw [wlistL_wT', List.map_map, List.map_append, List.map_replicate, List.map_replicate]
  rfl

/-- The size of the word of a bent state. -/
theorem wsC_wT (a b : ℕ) : wsC (wT Sum.inl (List.replicate a false ++ List.replicate b true)) = q ^ (a + b) := by
  rw [wsize_wT (fun _ => rfl), List.length_append, List.length_replicate, List.length_replicate]

/-- **A palette slot**: the literal word of its generator, its token and its value. -/
theorem odd_slot (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) {k : ℕ} (hk : k < (oddGens cc).length) :
    ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))).map (fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) =
        genW (2 ^ (cc.1 + 1)) (genAt cc k) ∧
      ev [(0, k, 0)] (wsO (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))), 1,
        flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (oddGens cc)[k].len 0
          fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys) ∧
      Boxed (wsO (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))))) 1
        (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (oddGens cc)[k].len 0
          fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys) := by
  have hY : wsO (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))) = q ^ (oddGens cc)[k].len := by
    rw [wsize_wT (fun _ => rfl), OGen.length_zsorts]
  obtain ⟨hkr, hkc, hm⟩ := odd_pal_mat cc hp hL hz hk
  refine ⟨?_, ev_congr (ev_mat k 0) (by rw [hkr, hkc, hm, hY]), (boxed_flat _ _ _).mono hY.symm (pow_zero _)⟩
  have h := genW_wT cc (genAt cc k)
  rw [wlistL_wT', List.map_map, ← getElem_oddGens cc hk] at h
  exact h

/-- **The leaf of the encoded state of a palette slot** (`leafSt`): `ι_Y σ_k` on `V^{|Y|}`. -/
theorem odd_leafSt (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1)
    (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q)
    {k : ℕ} (hk : k < (oddGens cc).length) :
    OddLeaf cc s A .empty (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))))
      (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (oddGens cc)[k].len 0
        fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys) := by
  have hk' : k < (oddGensC cc).length := by rw [← map_ofCode_oddGensC cc, List.length_map] at hk; exact hk
  obtain ⟨hgw, EK, hb⟩ := odd_slot cc hp hL hz hk
  have hnK := nK_wT cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
  rw [hgw] at hnK
  have EI := ev_iotaTok cc (A := A) hsz ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
  rw [hgw] at EI
  unfold OddLeaf
  refine ⟨leafSt (oddGensC cc).length (2 ^ (cc.1 + 1)) k (genW (2 ^ (cc.1 + 1)) (genAt cc k)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk', rfl⟩)), ?_, ?_⟩
  · rw [carIota_wT, nK_empty, hnK]
    rfl
  · have e : (leafSt (oddGensC cc).length (2 ^ (cc.1 + 1)) k (genW (2 ^ (cc.1 + 1)) (genAt cc k))).1 =
        iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k)) ++ [(0, k, 0)] ++ [(2, 0, 0)] := by
      simp [leafSt]
    rw [e]
    refine ev_congr (ev_mul EI EK 0 0) ?_
    have hG := boxed_oddConj (s := s) (A := A) cc .empty (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))))
      (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (oddGens cc)[k].len 0
        fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys)
    rw [nK_empty] at hG
    rw [wsC_wT, nK_empty, Nat.zero_add, bendF_zero (hG.mono rfl (pow_zero _)), carConj_empty cc hb, wsize_carWord]

/-- **The leaf of the bent encoded adjoint of a palette slot** (`leafAdj`): `(1 ⊗ σ_k^* ι_X^*) cup` on
`(V^∨)^{|X|}`. -/
theorem odd_leafAdj (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1)
    (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q)
    {k : ℕ} (hk : k < (oddGens cc).length) :
    OddLeaf cc s A (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))) .empty
      (fadj (wsO (wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))))) 1
        (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (oddGens cc)[k].len 0
          fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys)) := by
  have hk' : k < (oddGensC cc).length := by rw [← map_ofCode_oddGensC cc, List.length_map] at hk; exact hk
  have hcup := cupSlot cc hp hL hz
  obtain ⟨hgw, EK, -⟩ := odd_slot cc hp hL hz hk
  have hnK := nK_wT cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
  rw [hgw] at hnK
  have EI := ev_iotaTok cc (A := A) hsz ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
  rw [hgw] at EI
  set X := wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) with hX
  set tk := flat (C := Fin (repDeg cc) → Fin cc.2.2.1) (oddGens cc)[k].len 0
    (fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys) with htk
  unfold OddLeaf
  refine ⟨leafAdj (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc) k (genW (2 ^ (cc.1 + 1)) (genAt cc k)),
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk', rfl⟩)), ?_, ?_⟩
  · rw [carIota_wT, nK_empty, hnK]
    simp [leafAdj]
  · have EF := ev_mul (ev_adj EK 0 0) (ev_adj EI 0 0) 0 0
    have hG : Boxed (q ^ 0) (q ^ nK cc X)
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X .empty (fadj (wsO X) 1 tk)) :=
      boxed_oddConj cc X .empty _
    have EF' : ev ([(0, k, 0)] ++ [(4, 0, 0)] ++
        (iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k)) ++ [(4, 0, 0)]) ++ [(2, 0, 0)])
        (q ^ 0, q ^ nK cc X,
          carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X .empty (fadj (wsO X) 1 tk)) :=
      ev_congr EF (by rw [carConj_toEmpty, wsize_carWord, pow_zero])
    have EB := ev_bendTok cc hcup EF' hG
    have e : (leafAdj (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc) k
        (genW (2 ^ (cc.1 + 1)) (genAt cc k))).1 =
        bendTok q (2 ^ (cc.1 + 1) - 1) (nK cc X) ([(0, k, 0)] ++ [(4, 0, 0)] ++
          (iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k)) ++ [(4, 0, 0)]) ++ [(2, 0, 0)]) := by
      rw [hnK, repCard_eq cc]
      simp [leafAdj]
    rw [e]
    refine ev_congr EB ?_
    rw [wsC_wT, nK_empty, pow_zero]

/-- **The leaf of the bent encoded identity of a sort** (`leafId`): `(1 ⊗ ι ι^*) cup` on `(V^∨)^k V^k`. -/
theorem odd_leafId (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1)
    (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q)
    (x : OddSort (2 ^ (cc.1 + 1))) :
    OddLeaf cc s A (.letter (sortO cc x)) (.letter (sortO cc x)) (fid q) := by
  have hcup := cupSlot cc hp hL hz
  have EJ : ev [(0, iotaSlot cc x, 0)] (q ^ sortK cc x, q, s.mat A (iotaSlot cc x)) :=
    ev_sizes (ev_mat _ 0) (hsz x).1 (hsz x).2
  have EF := ev_mul EJ (ev_adj EJ 0 0) 0 0
  have hG : Boxed (q ^ sortK cc x) (q ^ sortK cc x) (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A)
      (.letter (sortO cc x)) (.letter (sortO cc x)) (fid q)) := by
    have h := boxed_oddConj (s := s) (A := A) cc (.letter (sortO cc x)) (.letter (sortO cc x)) (fid q)
    rwa [nK_letter] at h
  have EF' : ev ([(0, iotaSlot cc x, 0)] ++ ([(0, iotaSlot cc x, 0)] ++ [(4, 0, 0)]) ++ [(2, 0, 0)])
      (q ^ sortK cc x, q ^ sortK cc x, carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A)
        (.letter (sortO cc x)) (.letter (sortO cc x)) (fid q)) :=
    ev_congr EF (by rw [carConj_fid_letter])
  have EB := ev_bendTok cc hcup EF' hG
  unfold OddLeaf
  refine ⟨leafId (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc) (sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)),
    List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 (sortIdx_lt cc x), rfl⟩), ?_, ?_⟩
  · rw [carIota_wT, nK_letter]
    rfl
  · rw [nK_letter]
    have e : (leafId (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc)
        (sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val))).1 = bendTok q (2 ^ (cc.1 + 1) - 1) (sortK cc x)
          ([(0, iotaSlot cc x, 0)] ++ ([(0, iotaSlot cc x, 0)] ++ [(4, 0, 0)]) ++ [(2, 0, 0)]) := by
      rw [repCard_eq cc]
      rfl
    rw [e]
    refine ev_congr EB ?_
    rw [wsC_wT, pow_zero]

/-- **The leaf row of a primitive state of the column form** (`oddLeafD`): every primitive map of the sorts has a
listed leaf whose literal word is the word of its bent state and whose tokens evaluate to the bent state. -/
theorem odd_leafRow (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1)
    (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q)
    {X Y : Word (OddSort (2 ^ (cc.1 + 1)) ⊕ Empty)} {F : FM} (hF : oddPrimMap cc X Y F) : OddLeaf cc s A X Y F := by
  rcases hF with ⟨rfl, g, hg, rfl, rfl⟩ | ⟨rfl, t, ⟨-, g, hg, rfl, rfl⟩, rfl⟩ | ⟨x, rfl, rfl, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hg
    exact odd_leafSt cc hp hL hz hsz hk
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hg
    exact odd_leafAdj cc hp hL hz hsz hk
  · exact odd_leafId cc hp hL hz hsz x

/-- **The tokens of the pull back** (`oddPull`) evaluate to the tensor isometry of `V_{L,0} V_{L,0}`. -/
theorem ev_oddPull (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q) :
    ev (oddPull cc).1 (q ^ (2 * 2 ^ (cc.1 + 1)), (oddPull cc).2,
      carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (wT (sortO cc) [eS, eS])) := by
  have E := ev_iotaTok cc (A := A) hsz [eS, eS]
  have e1 : ([eS, eS] : List (OddSort (2 ^ (cc.1 + 1)))).map
      (fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) = [0, 0] := by
    simp [eS, sortIdx]
  rw [e1, wsize_carWord, nK_eS] at E
  refine ev_sizes E rfl ?_
  show q * (q * 1) = (cc.2.2.1 ^ repDeg cc) ^ 2
  rw [repCard_eq cc]
  ring

end Tokens

/-! ### The tested span -/

section Span

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {lay : ColsLayout} {Lz : List ℝ}

local notation "Ge" => real (gl (gl M.R M.D) (litD M.R M.D (litWord s lay carIota)))
local notation "GX" => flatG (d := M.d) M.R M.D (litWord s lay carIota) (catG M)
local notation "wsX" => SymPlGH.Decision.Diagram.wsize (nLx (Θ := s.Sym ⊕ s.Rem) (carNL cc))
local notation "JX" => wenc M.r (gl (gl M.R M.D) (litD M.R M.D (litWord s lay carIota))) (nLx (carNL cc))
  (jLx s A lay carIota) (s.mat A lay.1.1)
local notation "TX" => fun a : ColIdx lay => wmap Sum.inr (colT s lay a)

/-- **The leaf test at the primitive states of the column form** (Section 43, the first test): the encoding of every
primitive state lies in the span of the columns at its word. -/
theorem odd_hleafD {pb : List MTok × ℕ} (hC : ColCert M lay carIota (carNL cc) pb)
    (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) (hleaf : leafOKC s lay (oddLeafD cc) = true)
    (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q) :
    ∀ X, ∀ p ∈ encPrims cc s A X, fmul (M.r.osz (Ge (wmap Sum.inl X))) (wsX (wmap Sum.inl X)) 1
      (JX (wmap Sum.inl X)) p ∈
        ColSpan M.r (gl M.R M.D) (litD M.R M.D (litWord s lay carIota)) GX TX (colR s A lay) (wmap Sum.inl X) := by
  rintro W σ ⟨X, Y, F, hF, rfl, rfl⟩
  obtain ⟨kw, hkw, hw, hev⟩ := odd_leafRow cc hp hL hz hsz hF
  have hr := leafOKC_spec hleaf kw hkw
  rw [hw] at hr
  exact col_leaf hC hr hev

/-- **Literal states at the tested word `V_{L,0} V_{L,0}` over the palette lie in the tested span** (Sections 43 and 44,
in column form through the carriers): the premise `hT` of `sortedOdd_frt_of_lit`, at a passing
certificate in column form whose shape lists the palette of the cyclic datum, given encoding slots of the sorts that
are isometries of the sizes of their carrier words and the span of the generated maps at the tested word
(`ColsGS`). The literal state is encoded through the carriers (`odd_litGen_carConj`), moved to `V^{2h}` and pulled
back by `ι_{L,0} ⊗ ι_{L,0}` (`oddPull`). -/
theorem oddColSpan (hC : ColCert M lay carIota (carNL cc) (oddPull cc))
    (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) (hck : oddColsCheck cc s lay = true)
    (hsz : ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q)
    (hio : ∀ x, fmul q (q ^ sortK cc x) q (fadj (q ^ sortK cc x) q (s.mat A (iotaSlot cc x)))
      (s.mat A (iotaSlot cc x)) = fid q)
    (S : Set FM) (hGS : ColsGS M lay S) :
    ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      LitF (oddNL cc) (OddBase cc (sortO cc)) .empty (wT (sortO cc) [eS, eS]) 0 2 (fun y _ => t y) →
      flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈ Submodule.span ℂ S := by
  obtain ⟨hleaf, hcups, -, htest⟩ := oddColsCheck_spec cc hck
  intro t ht
  obtain ⟨-, -, hg⟩ := ht
  have hnK := nK_eS cc
  -- the literal state encoded through the carriers, moved to the tested word `V^{2h}`
  have hT := odd_litGen_carConj cc hp hL hz hC.gens hcups hsz hio hg
  have co : Coh (carNL cc) (BaseP (PhysBaseW s A lay (carNL cc) carIota) (encPrims cc s A))
      (carWord (sortEW cc) (wT (sortO cc) [eS, eS]))
      (canonL (List.replicate (2 * 2 ^ (cc.1 + 1)) (Sum.inl true : Bool ⊕ Empty))) :=
    coh_of_wlistL (by rw [wlistL_carWord, wlistL_canonL, hnK])
  have h2 := LitGen.comp hT co.2
  have hb : Boxed (wsC (carWord (sortEW cc) (wT (sortO cc) [eS, eS]))) (wsC (carWord (sortEW cc) .empty))
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) .empty (wT (sortO cc) [eS, eS])
        (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y))) := boxed_fmul _ _ _ _ _
  rw [← co.1, fmul_fid_left hb] at h2
  have hFb : Boxed (wsO (wT (sortO cc) [eS, eS])) 1
      (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y)) :=
    (boxed_flat _ _ _).mono (by show q ^ 2 = q * (q * 1); ring) (pow_zero _)
  rw [carConj_empty cc hFb, wsize_carWord cc (wT (sortO cc) [eS, eS]), hnK] at h2
  -- the sizes of the tested word and of the pull back
  have e1 : wsX (canonL ((List.replicate (2 * 2 ^ (cc.1 + 1)) (Sum.inl true : Bool ⊕ Empty)).map Sum.inl)) =
      q ^ (2 * 2 ^ (cc.1 + 1)) := by
    rw [wsize_canonL, List.map_map, List.map_replicate, List.prod_replicate]
    rfl
  have e2 : (oddPull cc).2 = wsO (wT (sortO cc) [eS, eS]) := by
    show (cc.2.2.1 ^ repDeg cc) ^ 2 = q * (q * 1)
    rw [repCard_eq cc]
    ring
  have hP := RowsTok.ev_sizes (ev_oddPull cc (A := A) hsz) e1.symm rfl
  refine colCertSpan hC (odd_hw₀C cc htest) hP (encPrims cc s A) (encPrims_boxed cc)
    (odd_hadjC cc hp hL hz hC.gens hcups hsz) (carDu cc) (odd_hcapC cc hp hL hz hC.gens hcups)
    (odd_hcupC cc hp hL hz hcups) (odd_hleafD cc hC hp hL hz hleaf hsz) S hGS ?_ ?_
  · rw [e2]
    exact hFb
  · rw [e1, e2]
    exact h2

end Span

end SymPlGH.Decision.Compile.Bal.OddPal
