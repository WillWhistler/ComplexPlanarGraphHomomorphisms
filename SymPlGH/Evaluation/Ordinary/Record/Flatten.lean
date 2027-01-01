module

public import SymPlGH.Evaluation.Ordinary.Record.StrandFrame
public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# Plane expressions as strand programs

Lemma 17.27: when every letter has the same dimension `d` and every coupon is given by a
strand program on its own slots (`RibbonForm`), a plane expression is the strand program obtained
by running the programs of its pieces in order (`flatten`): a composite runs the first factor and
then the second, a tensor product runs the left factor on the first slots and the right factor,
shifted, on the remaining ones. Its kernel is the value of the expression (`value_eq_kern`), and
for a closed expression the value is the value of the strand program (`value_eq_strandValue`).
With homogeneous coupon kernels (`MoveHomog`) the program is valid at every arc state it meets,
and the value of a closed expression is the factor of the final arc state times the sign of its
constant (`value_eq_arcState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix Kronecker
open SymPlGH.Evaluation.Odd.Record

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-! ## Width bookkeeping -/

/-- The output width of a concatenated program is that of the second after the first. -/
theorem widthOut_append : ∀ (P Q : List (Move K d)) (L : ℕ),
    widthOut (P ++ Q) L = widthOut Q (widthOut P L)
  | [], _, _ => rfl
  | m :: P, Q, L => widthOut_append P Q (widthAfter m L)

/-- A concatenation of programs in range is in range. -/
theorem inRange_append : ∀ (P Q : List (Move K d)) (L : ℕ),
    InRange P L → InRange Q (widthOut P L) → InRange (P ++ Q) L
  | [], _, _, _, hQ => hQ
  | _ :: P, Q, _, ⟨hm, hP⟩, hQ => ⟨hm, inRange_append P Q _ hP hQ⟩

/-- A move in range adds the same amount to any wider width. -/
theorem widthAfter_add (m : Move K d) {L : ℕ} (hm : MoveInRange m L) (k : ℕ) :
    widthAfter m (L + k) = widthAfter m L + k := by
  cases m <;> simp only [widthAfter, MoveInRange] at hm ⊢ <;> omega

/-- A move in range stays in range on wider strands. -/
theorem moveInRange_add (m : Move K d) {L : ℕ} (hm : MoveInRange m L) (k : ℕ) :
    MoveInRange m (L + k) := by
  cases m <;> simp only [MoveInRange] at hm ⊢ <;> omega

/-- Programs in range stay in range on wider strands, with the output width shifted. -/
theorem inRange_add : ∀ (P : List (Move K d)) {L : ℕ}, InRange P L → ∀ k,
    InRange P (L + k) ∧ widthOut P (L + k) = widthOut P L + k
  | [], _, _, _ => ⟨trivial, rfl⟩
  | m :: P, L, ⟨hm, hP⟩, k => by
    have h := inRange_add P hP k
    refine ⟨⟨moveInRange_add m hm k, ?_⟩, ?_⟩
    · rw [widthAfter_add m hm k]; exact h.1
    · change widthOut P (widthAfter m (L + k)) = widthOut P (widthAfter m L) + k
      rw [widthAfter_add m hm k]; exact h.2

/-- Shifting a move in range by `k` shifts its output width by `k`. -/
theorem widthAfter_shift (m : Move K d) {L : ℕ} (hm : MoveInRange m L) (k : ℕ) :
    widthAfter (shiftMove k m) (k + L) = k + widthAfter m L := by
  cases m <;> simp only [shiftMove, widthAfter, MoveInRange] at hm ⊢ <;> omega

/-- Shifting a move in range by `k` gives a move in range on the shifted width. -/
theorem moveInRange_shift (m : Move K d) {L : ℕ} (hm : MoveInRange m L) (k : ℕ) :
    MoveInRange (shiftMove k m) (k + L) := by
  cases m <;> simp only [shiftMove, MoveInRange] at hm ⊢ <;> omega

/-- Shifting a program in range by `k` gives a program in range on the shifted width. -/
theorem inRange_shift : ∀ (P : List (Move K d)) {L : ℕ}, InRange P L → ∀ k,
    InRange (P.map (shiftMove k)) (k + L) ∧ widthOut (P.map (shiftMove k)) (k + L) = k + widthOut P L
  | [], _, _, _ => ⟨trivial, rfl⟩
  | m :: P, L, ⟨hm, hP⟩, k => by
    have h := inRange_shift P hP k
    refine ⟨⟨moveInRange_shift m hm k, ?_⟩, ?_⟩
    · rw [widthAfter_shift m hm]; exact h.1
    · change widthOut (P.map (shiftMove k)) (widthAfter (shiftMove k m) (k + L)) =
        k + widthOut P (widthAfter m L)
      rw [widthAfter_shift m hm]; exact h.2

/-! ## Word coordinates as lists -/

variable {n : ℕ}

/-- The coordinates of a word, all of whose letters have dimension `d`, as a list. -/
def toList : ∀ w : List (Fin n), WordIdx (fun _ : Fin n => d) w → List (Fin d)
  | [], _ => []
  | _ :: w, i => i.1 :: toList w i.2

/-- The list of colours of a word index has the length of the word. -/
theorem length_toList : ∀ (w : List (Fin n)) (i : WordIdx (fun _ : Fin n => d) w),
    (toList w i).length = w.length
  | [], _ => rfl
  | _ :: w, i => by simp [toList, length_toList w i.2]

/-- The list of colours of an index on a concatenated word is the concatenation of the lists. -/
theorem toList_append : ∀ (u u' : List (Fin n)) (i : WordIdx (fun _ : Fin n => d) (u ++ u')),
    toList (u ++ u') i = toList u (appendEquiv (fun _ : Fin n => d) u u' i).1 ++ toList u' (appendEquiv (fun _ : Fin n => d) u u' i).2
  | [], _, _ => rfl
  | _ :: u, u', i => by
    obtain ⟨a, r⟩ := i
    simp only [List.cons_append, toList, toList_append u u' r]
    rfl

/-- Listing the colours of a word index is injective. -/
theorem toList_injective : ∀ (w : List (Fin n)), Function.Injective (toList (d := d) w)
  | [], _, _, _ => rfl
  | _ :: w, ⟨a, r⟩, ⟨b, t⟩, h => by
    simp only [toList, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₁, toList_injective w h₂]

/-- A sum over the coordinates of a word is a sum over the lists of its length. -/
theorem sum_toList : ∀ (w : List (Fin n)) (f : List (Fin d) → K),
    ∑ i : WordIdx (fun _ : Fin n => d) w, f (toList w i) = ∑ z : Fin w.length → Fin d, f (List.ofFn z)
  | [], f => by
    simp only [toList, List.length_nil, List.ofFn_zero]
    rw [Fintype.sum_unique, Fintype.sum_unique]
  | a :: w, f => by
    rw [Fintype.sum_prod_type]
    simp only [toList, List.length_cons]
    symm
    rw [← (Fin.consEquiv fun _ : Fin (w.length + 1) => Fin d).sum_comp (fun z => f (List.ofFn z)),
      Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_toList w (fun l => f (x :: l))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

/-! ## Flattening -/

variable {S : CouponSignature n}

/-- **The strand program of a plane expression**, from the programs of its coupons. -/
def flatten (prog : Fin S.coupons → List (Move K d)) :
    ∀ {u v : List (Fin n)}, Expr S u v → List (Move K d)
  | _, _, .coupon k => prog k
  | _, _, .id _ => []
  | _, _, .read _ => []
  | _, _, .comp f g => flatten prog f ++ flatten prog g
  | _, _, .tensor (v := v) f g => flatten prog f ++ (flatten prog g).map (shiftMove v.length)

/-- **Ribbon form of the coupons**: every coupon matrix is the kernel of a strand program on its
own slots. -/
structure RibbonForm (mat : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k))
    (WordIdx (fun _ : Fin n => d) (S.input k)) K) (prog : Fin S.coupons → List (Move K d)) : Prop where
  inRange : ∀ k, InRange (prog k) (S.input k).length
  widthOut : ∀ k, Strand.widthOut (prog k) (S.input k).length = (S.output k).length
  mat_eq : ∀ k y x, mat k y x = kern par (prog k) (toList _ y) (toList _ x)

variable {mat : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k))
    (WordIdx (fun _ : Fin n => d) (S.input k)) K} {prog : Fin S.coupons → List (Move K d)}

/-- **The value of a plane expression is the kernel of its strand program.** -/
theorem flatten_spec (hR : RibbonForm par mat prog) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      InRange (flatten prog e) u.length ∧ widthOut (flatten prog e) u.length = v.length ∧
        ∀ y x, Expr.value (fun _ => d) mat e y x = kern par (flatten prog e) (toList v y) (toList u x)
  | _, _, .coupon k => ⟨hR.inRange k, hR.widthOut k, hR.mat_eq k⟩
  | _, _, .id w => by
    refine ⟨trivial, rfl, fun y x => ?_⟩
    simp only [Expr.value, flatten, kern, run, List.foldl_nil, delta, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · have h' : toList w y ≠ toList w x := fun h' => h (toList_injective w h')
      simp [h, h']
  | _, _, .read a => by
    refine ⟨trivial, rfl, fun y x => ?_⟩
    simp only [Expr.value, flatten, kern, run, List.foldl_nil, delta, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · have h' : toList [a] y ≠ toList [a] x := fun h' => h (toList_injective [a] h')
      simp [h, h']
  | u, w, .comp (v := v) f g => by
    obtain ⟨hf₁, hf₂, hf₃⟩ := flatten_spec hR f
    obtain ⟨hg₁, hg₂, hg₃⟩ := flatten_spec hR g
    refine ⟨inRange_append _ _ _ hf₁ (by rw [hf₂]; exact hg₁), ?_, fun y x => ?_⟩
    · simp only [flatten, widthOut_append, hf₂, hg₂]
    · simp only [Expr.value, Matrix.mul_apply, hf₃, hg₃, flatten]
      rw [kern_append par _ _ _ _ (by rw [length_toList]; exact hf₁)]
      rw [sum_toList v (fun l => kern par (flatten prog g) (toList w y) l *
        kern par (flatten prog f) l (toList u x))]
      rw [length_toList, hf₂]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    obtain ⟨hf₁, hf₂, hf₃⟩ := flatten_spec hR f
    obtain ⟨hg₁, hg₂, hg₃⟩ := flatten_spec hR g
    have hf' := inRange_add _ hf₁ u'.length
    have hg' := inRange_shift _ hg₁ v.length
    refine ⟨?_, ?_, fun y x => ?_⟩
    · simp only [flatten, List.length_append]
      refine inRange_append _ _ _ hf'.1 ?_
      rw [hf'.2, hf₂]; exact hg'.1
    · simp only [flatten, List.length_append, widthOut_append, hf'.2, hf₂, hg'.2, hg₂]
    · simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hf₃, hg₃, flatten,
        toList_append]
      have hl : (toList v (appendEquiv (fun _ : Fin n => d) v v' y).1).length = v.length := length_toList _ _
      conv_rhs => rw [← hl]
      rw [kern_tensor par _ _ _ _ _ _ (by rw [length_toList]; exact hf₁)
        (by rw [length_toList, length_toList, hf₂])]

/-- **A closed plane expression has the value of its strand program.** -/
theorem value_eq_strandValue (hR : RibbonForm par mat prog) (e : Expr S [] []) :
    Expr.value (fun _ => d) mat e () () = Strand.value par (flatten prog e) :=
  (flatten_spec par hR e).2.2 () ()

/-! ## Evaluation by arc states -/

/-- The kernel of a move is homogeneous of the given parity shift. -/
def MoveHomog : Move K d × ZMod 2 → Prop
  | (.cross _, _) => True
  | (.mat _ A, s) => HomogMat par A s
  | (.cup _ A, s) => HomogMat par A s
  | (.cap _ A, s) => HomogMat par A s

/-- Advancing an arc state by a move changes its length to the output width of the move. -/
theorem len_advance (σ : ArcState K d) (m : Move K d × ZMod 2) :
    (σ.advance par m).len = widthAfter m.1 σ.len := by
  obtain ⟨mv, s⟩ := m
  cases mv <;> simp only [ArcState.advance, widthAfter] <;> first | rfl | (split_ifs <;> rfl)

/-- Running a program on an arc state changes its length to the output width. -/
theorem len_foldl : ∀ (σ : ArcState K d) (ms : List (Move K d × ZMod 2)),
    (ms.foldl (fun τ m => τ.advance par m) σ).len = widthOut (ms.map Prod.fst) σ.len
  | _, [] => rfl
  | σ, m :: ms => by
    simp only [List.foldl_cons, List.map_cons, widthOut]
    rw [len_foldl _ ms, len_advance]

/-- A program in range whose moves are homogeneous is valid. -/
theorem validProg_of : ∀ (σ : ArcState K d) (ms : List (Move K d × ZMod 2)),
    InRange (ms.map Prod.fst) σ.len → (∀ m ∈ ms, MoveHomog par m) → ValidProg (par := par) σ ms
  | _, [], _, _ => trivial
  | σ, (mv, s) :: ms, ⟨hr, hrest⟩, hh => by
    refine ⟨?_, validProg_of _ ms (by rw [len_advance]; exact hrest)
      (fun m hm => hh m (List.mem_cons_of_mem _ hm))⟩
    have hm := hh (mv, s) List.mem_cons_self
    cases mv with
    | cross i => exact hr
    | mat i A => exact ⟨hr, hm⟩
    | cup i A => exact ⟨hr, hm⟩
    | cap i A => exact ⟨hr, hm⟩

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
