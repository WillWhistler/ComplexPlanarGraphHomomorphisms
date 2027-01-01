module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Q.QTestLinks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelSupport
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixAbsorb

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison of a type Q record with the relaxed cups

Lemma 17.27 (the frames of a
letter at a pair of labels project onto its support), Lemma 17.26.

In a rotation by a letter the cap contracts the first leg of the rotated state with the dual leg of the cup. The pure
cup of a letter at two labels is the relaxed cup (`qRelCup`: every strand paired with the inverse transition on the
reversed strand, equal bits) times the indicator of the letter coordinates in the support of the letter at these labels
(`qPureCupR_eq_ite`), and the relaxed cup is determined by its dual leg (`qRelCup_det`). When the rotated state
vanishes off the supports of its legs at the labels of the cups, the rotation has the same value with the pure and
with the relaxed cups (`value_rotLetterG_congr`, `value_rotWordG_congrI`). The decorated prefix state vanishes off the
supports along its label path when the atoms have labelled frames projecting onto the supports
(`suppW_prefix_of_value`), so the labelled four-copy expression has the same labelled evaluation with the pure and with
the relaxed cups at every exterior label (`lvalB_qCmpExpr_relCup`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## Rotations with cups restricted to selections -/

section Rotation

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {X : Type} (lt dl : X → Fin n)
  (cupA capA : List X → X → A) (hci : ∀ l x, inp (cupA l x) = []) (hco : ∀ l x, out (cupA l x) = [dl x, lt x])
  (hpi : ∀ l x, inp (capA l x) = [dl x, lt x]) (hpo : ∀ l x, out (capA l x) = [])
  {dim : Fin n → ℕ} {K : Type} [CommRing K]

include hci hco hpi hpo in
/-- The value of the rotation by a letter: the cap beside the identity, after the cup beside the state. -/
theorem value_rotLetterG_eq (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (rest : List X) (x : X)
    {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r)) :
    PExpr.value dim M (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) =
      ((PExpr.value dim M (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) ⊗ₖ
          (1 : Matrix (WordIdx dim (r ++ [lt x])) (WordIdx dim (r ++ [lt x])) K)).submatrix
            (appendEquiv dim [] (r ++ [lt x])) (appendEquiv dim [dl x, lt x] (r ++ [lt x])) :
          Matrix (WordIdx dim (r ++ [lt x])) (WordIdx dim ([dl x, lt x] ++ (r ++ [lt x]))) K) *
        ((((1 : Matrix (WordIdx dim [dl x]) (WordIdx dim [dl x]) K) ⊗ₖ
            ((PExpr.value dim M E ⊗ₖ (1 : Matrix (WordIdx dim [lt x]) (WordIdx dim [lt x]) K)).submatrix
              (appendEquiv dim (lt x :: r) [lt x]) (appendEquiv dim [] [lt x]))).submatrix
            (appendEquiv dim [dl x] ((lt x :: r) ++ [lt x])) (appendEquiv dim [dl x] ([] ++ [lt x])) :
            Matrix (WordIdx dim ([dl x, lt x] ++ (r ++ [lt x]))) (WordIdx dim [dl x, lt x]) K) *
          PExpr.value dim M (castP (hci rest x) (hco rest x) (.atom (cupA rest x)))) :=
  rfl

open Classical in
include hci hco hpi hpo in
/-- **The rotation by a letter with the cup and the cap restricted to a selection of the coordinates of the letter**
has the value of the rotation with the full cup and cap, when the state vanishes off the selection on its first leg
and the dual leg of the cup determines its letter leg among the coordinates the cap joins. -/
theorem value_rotLetterG_congr (M M' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (rest : List X) (x : X) {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r))
    (S : Fin (dim (lt x)) → Prop)
    (hE : PExpr.value dim M' E = PExpr.value dim M E)
    (hES : ∀ (o : Fin (dim (lt x))) (y : WordIdx dim r), PExpr.value dim M E (o, y) () ≠ 0 → S o)
    (hcup : ∀ (d : Fin (dim (dl x))) (e : Fin (dim (lt x))),
      PExpr.value dim M' (castP (hci rest x) (hco rest x) (.atom (cupA rest x))) (d, e, ()) () =
        if S e then PExpr.value dim M (castP (hci rest x) (hco rest x) (.atom (cupA rest x))) (d, e, ()) () else 0)
    (hcap : ∀ (d : Fin (dim (dl x))) (e : Fin (dim (lt x))),
      PExpr.value dim M' (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) () (d, e, ()) =
        if S e then PExpr.value dim M (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) () (d, e, ()) else 0)
    (hdet : ∀ (d : Fin (dim (dl x))) (e e' : Fin (dim (lt x))),
      PExpr.value dim M (castP (hci rest x) (hco rest x) (.atom (cupA rest x))) (d, e, ()) () ≠ 0 →
      PExpr.value dim M (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) () (d, e', ()) ≠ 0 → e = e') :
    PExpr.value dim M' (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) =
      PExpr.value dim M (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) := by
  rw [value_rotLetterG_eq, value_rotLetterG_eq, hE]
  ext j ⟨⟩
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨d, o, zr⟩ := z
  obtain ⟨d', e, ⟨⟩⟩ := w
  have a1 : (appendEquiv dim [dl x, lt x] (r ++ [lt x])) ((d, o, zr) : WordIdx dim ([dl x, lt x] ++ (r ++ [lt x]))) =
      ((d, o, ()), zr) := rfl
  have a2 : (appendEquiv dim [] (r ++ [lt x])) j = ((), j) := rfl
  have a3 : (appendEquiv dim [dl x] (lt x :: r ++ [lt x]))
      ((d, o, zr) : WordIdx dim ([dl x] ++ (lt x :: r ++ [lt x]))) = ((d, ()), (o, zr)) := rfl
  have a4 : (appendEquiv dim [dl x] (([] : List (Fin n)) ++ [lt x]))
      ((d', e, ()) : WordIdx dim ([dl x] ++ (([] : List (Fin n)) ++ [lt x]))) = ((d', ()), (e, ())) := rfl
  have a5 : (appendEquiv dim (lt x :: r) [lt x]) ((o, zr) : WordIdx dim (lt x :: r ++ [lt x])) =
      ((o, (appendEquiv dim r [lt x] zr).1), (appendEquiv dim r [lt x] zr).2) := rfl
  have a6 : (appendEquiv dim ([] : List (Fin n)) [lt x]) ((e, ()) : WordIdx dim (([] : List (Fin n)) ++ [lt x])) =
      ((), (e, ())) := rfl
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, a1, a2, a3, a4, a5, a6]
  rw [hcap d o, hcup d' e]
  by_cases ho : S o
  · by_cases he : S e
    · simp only [ho, he, ↓reduceIte]
    · simp only [ho, he, ↓reduceIte, mul_zero]
      by_cases hdd : ((d, ()) : WordIdx dim [dl x]) = (d', ())
      · have hd : d = d' := congrArg Prod.fst hdd
        subst hd
        by_cases hC : PExpr.value dim M (castP (hci rest x) (hco rest x) (.atom (cupA rest x))) (d, e, ()) () = 0
        · simp [hC]
        · by_cases hP : PExpr.value dim M (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) () (d, o, ()) = 0
          · rw [hP]; simp
          · exact absurd (hdet d e o hC hP ▸ ho) he
      · rw [Matrix.one_apply_ne hdd]; simp
  · simp only [ho, ↓reduceIte, zero_mul]
    by_cases hV : PExpr.value dim M E (o, (appendEquiv dim r [lt x] zr).1) () = 0
    · rw [hV]; simp
    · exact absurd (hES o _ hV) ho

include hci hco hpi hpo in
/-- **The legs of a rotation after the rotated letter are legs of the state**: a nonzero entry of the rotation by a
letter comes from a nonzero entry of the state at the same legs. -/
theorem exists_of_value_rotLetterG (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (rest : List X)
    (x : X) {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r)) (j : WordIdx dim (r ++ [lt x]))
    (h : PExpr.value dim M (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) j () ≠ 0) :
    ∃ o, PExpr.value dim M E (o, (appendEquiv dim r [lt x] j).1) () ≠ 0 := by
  rw [value_rotLetterG_eq, Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply, Finset.mul_sum] at hz
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨d, o, zr⟩ := z
  obtain ⟨d', e, ⟨⟩⟩ := w
  have a1 : (appendEquiv dim [dl x, lt x] (r ++ [lt x])) ((d, o, zr) : WordIdx dim ([dl x, lt x] ++ (r ++ [lt x]))) =
      ((d, o, ()), zr) := rfl
  have a2 : (appendEquiv dim [] (r ++ [lt x])) j = ((), j) := rfl
  have a3 : (appendEquiv dim [dl x] (lt x :: r ++ [lt x]))
      ((d, o, zr) : WordIdx dim ([dl x] ++ (lt x :: r ++ [lt x]))) = ((d, ()), (o, zr)) := rfl
  have a4 : (appendEquiv dim [dl x] (([] : List (Fin n)) ++ [lt x]))
      ((d', e, ()) : WordIdx dim ([dl x] ++ (([] : List (Fin n)) ++ [lt x]))) = ((d', ()), (e, ())) := rfl
  have a5 : (appendEquiv dim (lt x :: r) [lt x]) ((o, zr) : WordIdx dim (lt x :: r ++ [lt x])) =
      ((o, (appendEquiv dim r [lt x] zr).1), (appendEquiv dim r [lt x] zr).2) := rfl
  have a6 : (appendEquiv dim ([] : List (Fin n)) [lt x]) ((e, ()) : WordIdx dim (([] : List (Fin n)) ++ [lt x])) =
      ((), (e, ())) := rfl
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, a1, a2, a3, a4, a5, a6] at hw
  have hjz : j = zr := by
    by_contra hne
    rw [Matrix.one_apply_ne hne] at hw
    simp at hw
  subst hjz
  refine ⟨o, fun h0 => ?_⟩
  rw [h0] at hw
  simp at hw

/-- **The selection of the legs of the letters to be rotated**, by the positions of the letters: the leg of the
letter at position `i` selected by `S i`. -/
def SelI : (ℕ → ∀ x : X, Fin (dim (lt x)) → Prop) → ∀ (l : List X) (r : List (Fin n)),
    WordIdx dim (l.map lt ++ r) → Prop
  | _, [], _, _ => True
  | S, x :: l, r, (o, y) => S 0 x o ∧ SelI (fun i => S (i + 1)) l r y

omit [CommRing K] in
/-- Casting a pair index on `a :: L`. -/
theorem cast_cons_pairI {a : Fin n} {L L' : List (Fin n)} (h : L = L')
    (h2 : WordIdx dim (a :: L) = WordIdx dim (a :: L')) (o : Fin (dim a)) (z : WordIdx dim L) :
    cast h2 ((o, z) : WordIdx dim (a :: L)) = (o, cast (congrArg (WordIdx dim) h) z) := by
  subst h; rfl

omit [CommRing K] in
/-- The selection is invariant under reassociating casts. -/
theorem selI_cast_assoc (b : Fin n) : ∀ (S : ℕ → ∀ x : X, Fin (dim (lt x)) → Prop) (l : List X) (r : List (Fin n))
    (z : WordIdx dim ((l.map lt ++ r) ++ [b])),
    SelI lt S l (r ++ [b]) (cast (congrArg (WordIdx dim) (List.append_assoc _ _ _)) z) ↔
      SelI lt S l r (appendEquiv dim (l.map lt ++ r) [b] z).1
  | _, [], r, z => by simp only [SelI]
  | S, x :: l, r, (o, z) => by
    rw [cast_cons_pairI (List.append_assoc (l.map lt) r [b])]
    exact and_congr Iff.rfl (selI_cast_assoc b (fun i => S (i + 1)) l r z)

open Classical in
include hci hco hpi hpo in
/-- **The rotation by a list of letters with the cups and caps restricted to selections at the positions of the
letters** has the value of the rotation with the full cups and caps, when the state vanishes off the selections of the
legs of the letters and the dual leg of every cup determines its letter leg among the coordinates its cap joins. -/
theorem value_rotWordG_congrI (M M' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ (Lx : List X) {r : List (Fin n)} (E : PExpr A inp out [] (Lx.map lt ++ r))
      (S : ℕ → ∀ x : X, Fin (dim (lt x)) → Prop),
      (∀ i (hi : i < Lx.length) (d : Fin (dim (dl Lx[i]))) (e : Fin (dim (lt Lx[i]))),
        PExpr.value dim M' (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
          (.atom (cupA (Lx.drop (i + 1)) Lx[i]))) (d, e, ()) () =
          if S i Lx[i] e then PExpr.value dim M (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
            (.atom (cupA (Lx.drop (i + 1)) Lx[i]))) (d, e, ()) () else 0) →
      (∀ i (hi : i < Lx.length) (d : Fin (dim (dl Lx[i]))) (e : Fin (dim (lt Lx[i]))),
        PExpr.value dim M' (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
          (.atom (capA (Lx.drop (i + 1)) Lx[i]))) () (d, e, ()) =
          if S i Lx[i] e then PExpr.value dim M (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
            (.atom (capA (Lx.drop (i + 1)) Lx[i]))) () (d, e, ()) else 0) →
      (∀ i (hi : i < Lx.length) (d : Fin (dim (dl Lx[i]))) (e e' : Fin (dim (lt Lx[i]))),
        PExpr.value dim M (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
          (.atom (cupA (Lx.drop (i + 1)) Lx[i]))) (d, e, ()) () ≠ 0 →
        PExpr.value dim M (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
          (.atom (capA (Lx.drop (i + 1)) Lx[i]))) () (d, e', ()) ≠ 0 → e = e') →
      PExpr.value dim M' E = PExpr.value dim M E →
      (∀ y, PExpr.value dim M E y () ≠ 0 → SelI lt S Lx r y) →
      PExpr.value dim M' (rotWordG lt dl cupA capA hci hco hpi hpo Lx E) =
        PExpr.value dim M (rotWordG lt dl cupA capA hci hco hpi hpo Lx E)
  | [], _, E, _, _, _, _, hE, _ => by
    simp only [rotWordG, value_castP, hE]
  | x :: l, r, E, S, hcup, hcap, hdet, hE, hS => by
    simp only [rotWordG, value_castP]
    congr 1
    refine value_rotWordG_congrI M M' l _ (fun i => S (i + 1)) (fun i hi => hcup (i + 1) (by simp; omega))
      (fun i hi => hcap (i + 1) (by simp; omega)) (fun i hi => hdet (i + 1) (by simp; omega)) ?_ ?_
    · simp only [value_castP]
      congr 1
      refine value_rotLetterG_congr lt dl cupA capA hci hco hpi hpo M M' l x _ (S 0 x) ?_ ?_
        (hcup 0 (by simp)) (hcap 0 (by simp)) (hdet 0 (by simp))
      · simp only [value_castP, hE]
      · intro o y hy
        exact (hS _ hy).1
    · intro y hy
      simp only [value_castP, Matrix.submatrix_apply, Equiv.cast_apply] at hy
      obtain ⟨o, ho⟩ := exists_of_value_rotLetterG lt dl cupA capA hci hco hpi hpo M l x _ _ hy
      have h1 := (hS _ ho).2
      have h2 := (selI_cast_assoc lt (lt x) (fun i => S (i + 1)) l r _).mpr h1
      simpa using h2

/-- **Legs supported along a label path are selected** at the labels of the path, for the selections of the supports
of the letters at the labels of their positions. -/
theorem selI_of_suppW {Λ : Type} {dB : Fin n → ℕ} (emb : ∀ x, Fin (dim x) → Fin (dB x))
    (supp : ∀ x (_ _ : Λ), Fin (dB x) → Prop) : ∀ (f : ℕ → Λ) (Lx : List X) (r : List (Fin n))
    (π : Path Λ (Lx.map lt ++ r)), (∀ i (hi : i < (Lx.map lt ++ r).length + 1), π ⟨i, hi⟩ = f i) →
    ∀ y, suppW supp (Lx.map lt ++ r) π (padWordEmb emb _ y) →
      SelI lt (fun i x o => supp (lt x) (f i) (f (i + 1)) (emb (lt x) o)) Lx r y
  | _, [], _, _, _, _, _ => trivial
  | f, x :: l, r, π, hπ, (o, y), ⟨h0, hS⟩ => by
    refine ⟨?_, selI_of_suppW emb supp (fun i => f (i + 1)) l r (fun t => π t.succ) (fun i hi => hπ (i + 1)
      (by simp only [List.map_cons, List.cons_append, List.length_cons] at hi ⊢; omega)) y hS⟩
    have e0 := hπ 0 (by simp)
    have e1 := hπ 1 (by simp)
    show supp (lt x) (f 0) (f 1) (emb (lt x) o)
    rw [← e0, ← e1]
    exact h0

variable {inp' out' : A → List (Fin n)}

/-- Values of composites agree when the values of the parts agree. -/
theorem value_comp_congr (M M' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) {u v w : List (Fin n)}
    {f : PExpr A inp out u v} {g : PExpr A inp out v w} (hf : PExpr.value dim M' f = PExpr.value dim M f)
    (hg : PExpr.value dim M' g = PExpr.value dim M g) :
    PExpr.value dim M' (.comp f g) = PExpr.value dim M (.comp f g) := by
  show PExpr.value dim M' g * PExpr.value dim M' f = PExpr.value dim M g * PExpr.value dim M f
  rw [hf, hg]

/-- Values of tensor products agree when the values of the parts agree. -/
theorem value_tensor_congr (M M' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    {u v u' v' : List (Fin n)} {f : PExpr A inp out u v} {g : PExpr A inp out u' v'}
    (hf : PExpr.value dim M' f = PExpr.value dim M f) (hg : PExpr.value dim M' g = PExpr.value dim M g) :
    PExpr.value dim M' (.tensor f g) = PExpr.value dim M (.tensor f g) := by
  show (PExpr.value dim M' f ⊗ₖ PExpr.value dim M' g).submatrix _ _ =
    (PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix _ _
  rw [hf, hg]

/-- Values of identity expressions do not depend on the atom matrices. -/
theorem value_id_congr (M M' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (w : List (Fin n)) :
    PExpr.value dim M' (PExpr.id (A := A) (inp := inp) (out := out) w) = PExpr.value dim M (.id w) := rfl

/-- Values of cast expressions agree when the values of the expressions agree. -/
theorem value_castP_congr (M M' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : PExpr A inp out u v}
    (h : PExpr.value dim M' e = PExpr.value dim M e) :
    PExpr.value dim M' (castP hu hv e) = PExpr.value dim M (castP hu hv e) := by
  rw [value_castP, value_castP, h]

end Rotation

/-! ## Blocks transported along equalities of words -/

section Cast

variable {n : ℕ} {Λ : Type} {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- Heterogeneously equal blocks are equal after casting. -/
theorem castBlkW_eq_of_heq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K)
    (Y : Path Λ u' → Path Λ v' → Matrix (WordIdx dim v') (WordIdx dim u') K) (h : HEq X Y) :
    castBlkW hu hv X = Y := by
  subst hu; subst hv; exact eq_of_heq h

/-- Conjugating blocks respects heterogeneous equality. -/
theorem heq_conjBlk (σ : K →+* K) {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K)
    (Y : Path Λ u' → Path Λ v' → Matrix (WordIdx dim v') (WordIdx dim u') K) (h : HEq X Y) :
    HEq (fun (q : Path Λ v) (p : Path Λ u) => (X p q)ᵀ.map σ)
      (fun (q : Path Λ v') (p : Path Λ u') => (Y p q)ᵀ.map σ) := by
  subst hu; subst hv; rw [eq_of_heq h]

/-- Supports along a label path given for every word transport along equalities of the words. -/
theorem suppW_cast {dB : Fin n → ℕ} (emb : ∀ x, Fin (dim x) → Fin (dB x)) (supp : ∀ x (_ _ : Λ), Fin (dB x) → Prop)
    (P : ∀ w : List (Fin n), Path Λ w) {w w' : List (Fin n)} (h : w = w') (hT : WordIdx dim w' = WordIdx dim w)
    (y : WordIdx dim w') (hs : suppW supp w (P w) (padWordEmb emb w (cast hT y))) :
    suppW supp w' (P w') (padWordEmb emb w' y) := by
  subst h; exact hs

end Cast

namespace Ribbon

open SymPlGH.Decision.Spaces Word CodeLegs SymPlGH.Evaluation.Ordinary

/-! ## The pure cups and the relaxed cups -/

section RelCups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {μ : Fin T.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  {K : Type} [CommRing K]

/-- **The partner of a transition coordinate** is the coordinate of the inverse transition on the reversed tuple. -/
theorem relPartner_trCoord (x : CompiledLetter N) (g : G) (ι : Fin (s (ρ.letter x)) → Fin k) :
    relPartner ρ hsd crd x (trCoord crd g ι) = trCoord crd g⁻¹ (ι ∘ cupRevIdx ρ s hsd x) := by
  simp only [relPartner, trCoord, Equiv.symm_apply_apply, jinv_crd, Function.comp_apply]

/-- The reversed cup index is surjective. -/
theorem cupRevIdx_surjective (x : CompiledLetter N) : Function.Surjective (cupRevIdx ρ s hsd x) := by
  intro t
  refine ⟨⟨s (ρ.letter x) - 1 - t.val, by have := t.isLt; have := hsd x; omega⟩, Fin.ext ?_⟩
  rw [cupRevIdx_val]
  have := t.isLt
  simp only
  omega

/-- **The partner of a strand coordinate determines it.** -/
theorem relPartner_injective (x : CompiledLetter N) : Function.Injective (relPartner ρ hsd crd x) := by
  intro c c' h
  have h' := finFunctionFinEquiv.injective h
  apply finFunctionFinEquiv.symm.injective
  funext t
  obtain ⟨j, rfl⟩ := cupRevIdx_surjective ρ hsd x t
  have := congrFun h' j
  exact (jinv_involutive crd).injective this

/-- **The relaxed cup is determined by its dual leg.** -/
theorem qRelCup_det (x : CompiledLetter N) (l m l' m' : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x))))
    (e e' : Fin (dQ (ρ.letter x))) (h : qRelCup ρ hsd spS crd (K := K) x l m (d, e, ()) () ≠ 0)
    (h' : qRelCup ρ hsd spS crd (K := K) x l' m' (d, e', ()) () ≠ 0) : e = e' := by
  classical
  simp only [qRelCup] at h h'
  split_ifs at h with hc
  · split_ifs at h' with hc'
    · apply (spS _).injective
      refine Prod.ext (relPartner_injective ρ hsd crd x (hc.1.symm.trans hc'.1)) (Fin.ext ?_)
      rw [← hc.2, ← hc'.2]
    · exact absurd rfl h'
  · exact absurd rfl h

include hspQ in
/-- A nonzero pure cup entry lies in the graded support of the letter. -/
theorem qPureCup_supp_of (x : CompiledLetter N) (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x))))
    (e : Fin (dQ (ρ.letter x))) (h : qPureCupR ρ hsd hμ spS crd spQ (K := K) x l m (d, e, ()) () ≠ 0) :
    grSuppOn (qCrd crd) s spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) := by
  obtain ⟨g, ιQ, ⟨hs₁, -⟩, h1, -⟩ := pureCupMat_ne_zero (c := ()) h
  exact ⟨g, ιQ, hs₁, h1.symm⟩

include hspQ in
/-- A nonzero pure cup entry gives a nonzero relaxed cup entry. -/
theorem qRelCup_ne_of_pure (hs : ∀ x, 0 < s x) (x : CompiledLetter N) (l m : J₀)
    (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x)))
    (h : qPureCupR ρ hsd hμ spS crd spQ (K := K) x l m (d, e, ()) () ≠ 0) :
    (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val := by
  obtain ⟨g, ιQ, ⟨hs₁, hs₂⟩, h1, h2⟩ := pureCupMat_ne_zero (c := ()) h
  obtain ⟨ι₁, b₁, rfl⟩ := hspQ _ _ _ _ _ hs₁
  obtain ⟨ι₂, b₂, he₂⟩ := hspQ _ _ _ _ _ hs₂
  have h1' : qBitEmb (hμ _) (spS _ e) = qBitEmb (hμ _) (trCoord crd g ι₁, b₁) := by
    rw [← trCoord_qCrd crd _ (hμ _) g ι₁ b₁]; exact h1
  have h2' : qBitEmb (hμ _) (spS _ d) = qBitEmb (hμ _) (trCoord crd g⁻¹ ι₂, b₂) := by
    rw [← trCoord_qCrd crd _ (hμ _) g⁻¹ ι₂ b₂, ← he₂]; exact h2
  have e1 := qBitEmb_injective (hs _) (hμ _) h1'
  have e2 := qBitEmb_injective (hs _) (hμ _) h2'
  have hj : ∀ j, ι₂ j = ι₁ (cupRevIdx ρ s hsd x j) ∧ b₂.val = b₁.val := fun j => by
    have := congrFun he₂ j
    simp only [Function.comp_apply] at this
    have h3 := finProdFinEquiv.injective this
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · show trCoord crd g⁻¹ ι₂ = relPartner ρ hsd crd x (trCoord crd g ι₁)
    rw [relPartner_trCoord]
    congr 1
    funext j
    exact (hj j).1
  · exact (hj ⟨0, by have := hs (ρ.letter (CompiledLetter.dualL x)); omega⟩).2

include hspQ in
/-- The relaxed cup agrees with the pure cup on its support. -/
theorem qPure_of_rel (hs : ∀ x, 0 < s x)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin (k * 2)),
      spQ (ρ.letter x) m l h ι' → spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
    (x : CompiledLetter N) (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x)))
    (hS : grSuppOn (qCrd crd) s spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e))
    (hR : (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val) :
    qPureCupR ρ hsd hμ spS crd spQ (K := K) x l m (d, e, ()) () = 1 := by
  obtain ⟨g, ιQ, hsp, he⟩ := hS
  obtain ⟨ι, b, rfl⟩ := hspQ _ _ _ _ _ hsp
  have he' : qBitEmb (hμ _) (spS _ e) = qBitEmb (hμ _) (trCoord crd g ι, b) := by
    rw [← trCoord_qCrd crd _ (hμ _) g ι b]; exact he.symm
  have e1 := qBitEmb_injective (hs _) (hμ _) he'
  have hd : spS _ d = (trCoord crd g⁻¹ (ι ∘ cupRevIdx ρ s hsd x), (spS _ d).2) :=
    Prod.ext (by rw [hR.1, e1, relPartner_trCoord]) rfl
  have hb : (spS _ d).2.val = b.val := by rw [hR.2, e1]
  unfold qPureCupR pureCupMatL pureCupMat
  refine ite_eq_left_of_eq_true _ _ (eq_true ⟨g, _, ⟨hsp, hspDual x m l g _ hsp⟩, he.symm, ?_⟩)
  show qBitEmb (hμ _) (spS _ d) = _
  rw [hd, ← trCoord_qCrd crd _ (hμ _) g⁻¹ _ (spS _ d).2]
  congr 1
  funext j
  exact congrArg _ (Prod.ext rfl (Fin.ext hb))

open Classical in
include hspQ in
/-- **The pure cup of type Q is the relaxed cup times the indicator of the letter coordinates in the support** of the
letter at the labels of its leg, when the supports are dual on the reversed wire. -/
theorem qPureCupR_eq_ite (hs : ∀ x, 0 < s x)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin (k * 2)),
      spQ (ρ.letter x) m l h ι' → spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
    (x : CompiledLetter N) (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))) :
    qPureCupR ρ hsd hμ spS crd spQ (K := K) x l m (d, e, ()) () =
      if grSuppOn (qCrd crd) s spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) then
        qRelCup ρ hsd spS crd (K := K) x l m (d, e, ()) () else 0 := by
  split_ifs with hS
  · by_cases hR : (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val
    · rw [qPure_of_rel ρ hsd hμ spS crd spQ hspQ hs hspDual x l m d e hS hR]
      unfold qRelCup
      exact (ite_eq_left_of_eq_true _ _ (eq_true hR)).symm
    · have h0 : qPureCupR ρ hsd hμ spS crd spQ (K := K) x l m (d, e, ()) () = 0 := by
        by_contra h0
        exact hR (qRelCup_ne_of_pure ρ hsd hμ spS crd spQ hspQ hs x l m d e h0)
      rw [h0]
      unfold qRelCup
      exact (ite_eq_right_of_eq_false _ _ (eq_false hR)).symm
  · by_contra h0
    exact hS (qPureCup_supp_of ρ hsd hμ spS crd spQ hspQ x l m d e h0)

end RelCups

/-! ## The blocks of the cups and caps at the cup paths -/

section CupBlocks

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {dQ : Fin Tb.letters → ℕ} {K : Type} [CommRing K] {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (σ : K →+* K)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)

/-- The block of a cup code is heterogeneously equal to the relaxed cup. -/
theorem qBlkU_cup_heq (a b : Fin kt → Fin D) (ctx : List (LabRef (1 + 2 * N)))
    (rest : List (CompiledLetter N × LabRef (1 + 2 * N))) (xi : CompiledLetter N × LabRef (1 + 2 * N)) :
    HEq (qBlkU ρ Bf σ cupQ a b (qCupCode ρ false ctx rest xi))
      (fun (p : Path J₀ ([] : List (Fin Tb.letters))) (q : Path J₀ [ρ.letter (CompiledLetter.dualL xi.1),
        ρ.letter xi.1]) => cupQ xi.1 (p 0) (q 1)) := by
  have h1 : HEq (qBase ρ Bf cupQ a b (Fin.natAdd _ (ρ.letter xi.1))
      (qNoRefs, ctx ++ bentLabs (rest.map Prod.snd), [revLab xi.2, xi.2])) (qCupBase ρ cupQ (ρ.letter xi.1)) := by
    unfold qBase
    rw [Fin.addCases_right]
    exact castBlkW_heq _ _ _
  exact h1.trans (qCupBase_letter ρ cupQ xi.1)

/-- **The block of the cup of a letter at its cup path** is the cup at its outer and middle labels. -/
theorem lvalB_qCup_cupPath (a b : Fin kt → Fin D) (ctx : List (LabRef (1 + 2 * N)))
    (rest : List (CompiledLetter N × LabRef (1 + 2 * N))) (xi : CompiledLetter N × LabRef (1 + 2 * N)) (l m : J₀)
    (j : WordIdx dQ [ρ.letter (CompiledLetter.dualL xi.1), ρ.letter xi.1])
    (i : WordIdx dQ ([] : List (Fin Tb.letters))) :
    lvalB (qBlkU ρ Bf σ cupQ a b) (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi)
        (.atom (qCupCode ρ false ctx rest xi)))
        (cupPath (ρ.letter (CompiledLetter.dualL xi.1)) (ρ.letter xi.1) l m, j) (atLabel l, i) = cupQ xi.1 l m j i := by
  rw [lvalB_castP_atom, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩),
    castBlkW_eq_of_heq _ _ _ _ (qBlkU_cup_heq ρ Bf σ cupQ a b ctx rest xi)]
  rfl

/-- **The block of the cap of a letter at its cup path** is the conjugate transposed cup at its outer and middle
labels. -/
theorem lvalB_qCap_cupPath (a b : Fin kt → Fin D) (ctx : List (LabRef (1 + 2 * N)))
    (rest : List (CompiledLetter N × LabRef (1 + 2 * N))) (xi : CompiledLetter N × LabRef (1 + 2 * N)) (l m : J₀)
    (j : WordIdx dQ ([] : List (Fin Tb.letters)))
    (i : WordIdx dQ [ρ.letter (CompiledLetter.dualL xi.1), ρ.letter xi.1]) :
    lvalB (qBlkU ρ Bf σ cupQ a b) (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi)
        (.atom (qCupCode ρ true ctx rest xi)))
        (atLabel l, j) (cupPath (ρ.letter (CompiledLetter.dualL xi.1)) (ρ.letter xi.1) l m, i) =
      σ (cupQ xi.1 l m i j) := by
  have h : HEq (qBlkU ρ Bf σ cupQ a b (qCupCode ρ true ctx rest xi))
      (fun (q : Path J₀ [ρ.letter (CompiledLetter.dualL xi.1), ρ.letter xi.1])
        (p : Path J₀ ([] : List (Fin Tb.letters))) => (cupQ xi.1 (p 0) (q 1))ᵀ.map σ) :=
    heq_conjBlk σ (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi) _ _
      (qBlkU_cup_heq ρ Bf σ cupQ a b ctx rest xi)
  rw [lvalB_castP_atom, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩),
    castBlkW_eq_of_heq _ _ _ _ h]
  rfl

end CupBlocks

/-! ## The support of the decorated prefix state -/

section Support

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)} {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
  {Dp : ℕ} {Cf : CodeFibre Φ Dp} {σ' : Fin Tb.letters → ι} {P : SymPlGH.Statement.Presentation D} {κ : P.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ} {dQ : Fin Tb.letters → ℕ}
  (emb : ∀ x, Fin (dQ x) → Fin (strandDim (d := sd) s x)) (hemb : ∀ x, Function.Injective (emb x)) {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
      P.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (cfg : ConfigRule N W)

include hinj hemb in
/-- **The decorated prefix state vanishes off the supports along its label path** (Section 17: the frames of a letter
at a pair of labels project onto its support): a nonzero entry of its value at the local matrices of an exterior label
has its embedded coordinates supported along the walk of its label references from that label, when the atoms of the
compiled expression have labelled frames projecting onto the supports. -/
theorem suppW_prefix_of_value {S : Set (RefAtom (withReaders Tb.signature))}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    {supp : ∀ x (_ _ : J₀), Fin (strandDim (d := sd) s x) → Prop} (hP : LetterProj Wf supp)
    (R : AtomRelL Φ Cf σ' P κ e s S kt (fun t => padBlk emb (Bf t)) Wf) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hS : ∀ a ∈ compiledAtomsS ρ cfg groups, a ∈ S) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (t : Fin kt → Fin D) (x₀ : J₀) (y : WordIdx dQ (w.map ρ.letter))
    (h : PExpr.value dQ (qRefMat ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t) x₀)
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) y () ≠ 0) :
    suppW supp (w.map ρ.letter) (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
      ((prefixStateL ρ cfg groups j).2.2.1.map (refLab (List.ofFn t, List.ofFn t)))) (padWordEmb emb _ y) := by
  set π : Path J₀ (w.map ρ.letter) := wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
    ((prefixStateL ρ cfg groups j).2.2.1.map (refLab (List.ofFn t, List.ofFn t))) with hπ
  have h1 : lvalB (forgetBlk (N := N) (Bf t)) (decorateL (compiledRefsL ρ cfg groups)
      (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) (π, y) (atLabel x₀, ()) ≠ 0 := by
    rw [lvalB_prefix_state_ref ρ roleOf tagTr lineR _ (Bf t) (hsupp t) x₀ hinj cfg groups j eb hb π y,
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact h
  have h2 : lvalB (Bf t) (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0) (π, y) (atLabel x₀, ()) ≠ 0 := by
    rw [show lvalB (forgetBlk (N := N) (Bf t)) (decorateL (compiledRefsL ρ cfg groups)
        (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) =
        lvalB (Bf t) (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0) from
      lvalB_prefix_forget ρ cfg (Bf t) groups j eb hb] at h1
    exact h1
  have h3 : lvalB (padBlk emb (Bf t)) (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0)
      (π, padWordEmb emb _ y) (atLabel x₀, ()) ≠ 0 := by
    rw [lvalB_padBlk_state emb hemb (Bf t) _ x₀ π (padWordEmb emb _ y),
      Finset.sum_eq_single y (fun y' _ hy' => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun e' => hy' (padWordEmb_injective emb hemb _ e').symm),
          zero_mul]) (fun hy => absurd (Finset.mem_univ y) hy),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
    exact h2
  exact suppW_of_lvalB_ne hP R _ (fun a ha => hS a (atoms_prefixExpr_sub ρ cfg groups hrun j eb hb a ha)) t x₀ π _ h3

end Support

/-! ## The comparison with the relaxed cups -/

section Comparison

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)} {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
  {Dp : ℕ} {Cf : CodeFibre Φ Dp} {σ' : Fin Tb.letters → ι} {P : SymPlGH.Statement.Presentation D} {κ : P.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y)) (hpos : ∀ x, 0 < s x)
  {μ : Fin Tb.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin (k * 2)),
    spQ (ρ.letter x) m l h ι' → spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
      P.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (hBflag : ∀ t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' → Bf t (k, r) = Bf t (k, r'))
  (σ : P.K →+* P.K) (hσ : ∀ z, σ (σ z) = z) (cfg : ConfigRule N W)

include hBflag hσ in
/-- The coded copies reading the second tuple have the value of the decorated state at the local matrices of the label
after the wires of their context, whatever the cups. -/
theorem value_qCopyT (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters)))
        P.K) (a b : Fin kt → Fin D) (x : J₀) (ctx : List (LabRef (1 + 2 * N))) {u v : List (Fin Tb.letters)}
    (P' : RefExprL (withReaders Tb.signature) (1 + 2 * N) u v) :
    PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x)
        (qCopyE ρ (fun c => qPrependAtom ctx (qWhichAtom true c)) (qPrependWhich_fst ctx true) P') =
      PExpr.value dQ (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (List.ofFn a, List.ofFn b))))) P' :=
  value_mapAtomsG (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x) _
    (qCouponCode (fun c => qPrependAtom ctx (qWhichAtom true c))) (qInpQ_coupon ρ _ (qPrependWhich_fst ctx true))
    (qOutQ_coupon ρ _ (qPrependWhich_fst ctx true))
    (fun c => eq_of_heq ((value_castP_heq (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x) _ _ _).trans
    ((qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
      (σ := σ) (cupQ := cupQ) (hBflag := hBflag) hσ a b).copyMT x ctx c))) P'

include hBflag hσ in
/-- The coded copy reading the first tuple has the value of the decorated state at the local matrices of the exterior
label, whatever the cups. -/
theorem value_qCopy0 (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters)))
        P.K) (a b : Fin kt → Fin D) (x : J₀) {u v : List (Fin Tb.letters)}
    (P' : RefExprL (withReaders Tb.signature) (1 + 2 * N) u v) :
    PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x)
        (qCopyE ρ (qWhichAtom false) (qWhichAtom_fst false) P') =
      PExpr.value dQ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x) P' :=
  value_mapAtomsG (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x) _ (qCouponCode (qWhichAtom false))
    (qInpQ_coupon ρ _ (qWhichAtom_fst false)) (qOutQ_coupon ρ _ (qWhichAtom_fst false))
    (fun c => eq_of_heq ((value_castP_heq (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x) _ _ _).trans
    ((qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
      (σ := σ) (cupQ := cupQ) (hBflag := hBflag) hσ a b).copyM0 x c))) P'

end Comparison

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
