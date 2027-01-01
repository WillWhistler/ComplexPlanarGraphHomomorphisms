module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedChain

/-!
# The field roles from letters read off by keys

See Lemma 17.27. The value of a field insertion, an odd field or an odd leaf at strand coordinates is
the product of its letters at positions of the strand lists (`evenFieldVal_eq_posVal`, `oddFieldVal_eq_posVal`,
`oddLeafVal_eq_posVal`), and the condition and the positions determine the lists (`evenFieldPos_det`, …). A nonzero
entry of its program is a nonzero value of its letters (`evenFieldT_posVal_ne`, …). With letters read off by keys, the
form of the atom and its output and input conditions follow (`evenField_lform_of_keys`, `evenField_out_of_keys`,
`evenField_kill_of_keys`, and likewise for the odd field and the odd leaf), and its block vanishes off the law when its
nonzero entries step the labels by the line and the tags (`evenField_hlaw_of_steps`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Conditions and positions -/

section Positions

variable {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a field insertion at strand coordinates**: the strands of the output `A` at `g.2.1`, the line
strands at `lt` and the strands of the input `A` at `g.1`. -/
def EvenFieldCond (g : G × G × G) (lt : G) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1)] ∧
    xs = [crd (lt, crdAt crd xs 0), crd (lt, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3)]

/-- **The positions of the letters of a field insertion**: the endpoint letter on the two line strands, the row letter
and the column letter from the strands of the input `A` to those of the output. -/
def evenFieldPos : Fin 3 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun _ xs => (crdAt crd xs 1, crdAt crd xs 0), fun ys xs => (crdAt crd ys 0, crdAt crd xs 2),
    fun ys xs => (crdAt crd ys 1, crdAt crd xs 3)]

omit [DecidableEq G] in
/-- The value of a field insertion is the value of its letters at their positions. -/
theorem evenFieldVal_eq_posVal [Monoid G] {K : Type} [Field K] (g : G × G × G) (lt : G)
    (M : Fin 3 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    evenFieldVal crd g lt (M 0) (M 1) (M 2) ys xs = posVal (EvenFieldCond crd g lt) (evenFieldPos crd) M ys xs := by
  unfold evenFieldVal posVal EvenFieldCond
  split_ifs <;> simp [Fin.prod_univ_three, evenFieldPos]

omit [DecidableEq G] in
/-- The condition and the positions of a field insertion determine the strand lists. -/
theorem evenFieldPos_det (g : G × G × G) (lt : G) (ys xs ys' xs' : List (Fin sd)) (h : EvenFieldCond crd g lt ys xs)
    (h' : EvenFieldCond crd g lt ys' xs') (hp : ∀ j, evenFieldPos crd j ys xs = evenFieldPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  simp only [evenFieldPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2
  constructor
  · rw [hy, hy', h1.1, h2.1]
  · rw [hx, hx', h0.1, h0.2, h1.2, h2.2]

/-- **The condition of an odd field at strand coordinates**: the four strands of the output `X` at `g.2.1`, the line
strands at `lt` and the strands of the input `A` at `g.1`. -/
def OddFieldCond (g : G × G × G) (lt : G) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
      crd (g.2.1, crdAt crd ys 3)] ∧
    xs = [crd (lt, crdAt crd xs 0), crd (lt, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3)]

/-- **The positions of the letters of an odd field**: the endpoint letter on the line strands, the row letter and the
column letter from the strands of the input `A` to the outer strands of the output `X`, and the cup letter of its two
inner strands. -/
def oddFieldPos : Fin 4 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun _ xs => (crdAt crd xs 1, crdAt crd xs 0), fun ys xs => (crdAt crd ys 0, crdAt crd xs 2),
    fun ys xs => (crdAt crd ys 3, crdAt crd xs 3), fun ys _ => (crdAt crd ys 2, crdAt crd ys 1)]

omit [DecidableEq G] in
/-- The value of an odd field is the value of its letters at their positions. -/
theorem oddFieldVal_eq_posVal [Monoid G] {K : Type} [Field K] (g : G × G × G) (lt : G)
    (M : Fin 4 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    oddFieldVal crd g lt (M 0) (M 1) (M 2) (M 3) ys xs = posVal (OddFieldCond crd g lt) (oddFieldPos crd) M ys xs := by
  unfold oddFieldVal posVal OddFieldCond
  split_ifs <;> simp [Fin.prod_univ_four, oddFieldPos]

omit [DecidableEq G] in
/-- The condition and the positions of an odd field determine the strand lists. -/
theorem oddFieldPos_det (g : G × G × G) (lt : G) (ys xs ys' xs' : List (Fin sd)) (h : OddFieldCond crd g lt ys xs)
    (h' : OddFieldCond crd g lt ys' xs') (hp : ∀ j, oddFieldPos crd j ys xs = oddFieldPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  simp only [oddFieldPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2 h3
  constructor
  · rw [hy, hy', h1.1, h3.2, h3.1, h2.1]
  · rw [hx, hx', h0.1, h0.2, h1.2, h2.2]

/-- **The condition of an odd leaf at strand coordinates**: the empty output, the line strands at `lt` and the four
strands of the input `X` at `g.1`. -/
def OddLeafCond (g : G × G × G) (lt : G) (ys xs : List (Fin sd)) : Prop :=
  ys = [] ∧
    xs = [crd (lt, crdAt crd xs 0), crd (lt, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3),
      crd (g.1, crdAt crd xs 4), crd (g.1, crdAt crd xs 5)]

/-- **The positions of the letters of an odd leaf**: the endpoint letter on the line strands, the cap letter of the
two inner strands of the input `X` and the cap letter of its outer strands. -/
def oddLeafPos : Fin 3 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun _ xs => (crdAt crd xs 1, crdAt crd xs 0), fun _ xs => (crdAt crd xs 4, crdAt crd xs 3),
    fun _ xs => (crdAt crd xs 5, crdAt crd xs 2)]

omit [DecidableEq G] in
/-- The value of an odd leaf is the value of its letters at their positions. -/
theorem oddLeafVal_eq_posVal [Monoid G] {K : Type} [Field K] (g : G × G × G) (lt : G)
    (M : Fin 3 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    oddLeafVal crd g lt (M 0) (M 1) (M 2) ys xs = posVal (OddLeafCond crd g lt) (oddLeafPos crd) M ys xs := by
  unfold oddLeafVal posVal OddLeafCond
  split_ifs <;> simp [Fin.prod_univ_three, oddLeafPos]

omit [DecidableEq G] in
/-- The condition and the positions of an odd leaf determine the strand lists. -/
theorem oddLeafPos_det (g : G × G × G) (lt : G) (ys xs ys' xs' : List (Fin sd)) (h : OddLeafCond crd g lt ys xs)
    (h' : OddLeafCond crd g lt ys' xs') (hp : ∀ j, oddLeafPos crd j ys xs = oddLeafPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  simp only [oddLeafPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2
  refine ⟨hy.trans hy'.symm, ?_⟩
  rw [hx, hx', h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

end Positions

/-! ## Nonzero entries of the programs -/

section Kernels

variable {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- **A nonzero entry of the program of a field insertion** is a nonzero value of its letters at their positions, when
one of its words has its length. -/
theorem evenFieldT_posVal_ne (t g g' h : G) (M : Fin 3 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((evenFieldT crd t g g' (M 0) (M 1) (M 2)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 2 ∨ xs.length = 4) :
    posVal (EvenFieldCond crd (g, g', h) t) (evenFieldPos crd) M ys xs ≠ 0 := by
  simp only [evenFieldT, List.map_cons, List.map_nil, TMove.toMove] at hk
  have hS := suppIn_mat par (suppIn_mat par (suppIn_cap par (suppIn_delta (K := K) xs) 0 (cfgL crd True t t (M 0))) 0
    (cfgL crd True g' g (M 1))) 1 (cfgL crd True g' g (M 2))
  obtain ⟨h1, x₃, hC, -, x₂, hR, -, x₀, x₁, hL, hx⟩ := hS ys hk
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, rest⟩⟩ <;> simp at h1
  simp [insertTwo, at'] at hC hR hx
  subst hx
  have hrest : rest = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hrest
  obtain ⟨-, i₁, i₀, rfl, rfl, hLm⟩ := exists_of_cfgL_ne crd hL
  obtain ⟨-, j₀, i₂, rfl, rfl, hRm⟩ := exists_of_cfgL_ne crd hR
  obtain ⟨-, j₁, i₃, rfl, rfl, hCm⟩ := exists_of_cfgL_ne crd hC
  refine posVal_ne_zero_iff.2 ⟨by simp [EvenFieldCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [evenFieldPos, crdAt, crdIdx_crd] using hLm
  · simpa [evenFieldPos, crdAt, crdIdx_crd] using hRm
  · simpa [evenFieldPos, crdAt, crdIdx_crd] using hCm

/-- **A nonzero entry of the program of an odd field** is a nonzero value of its letters at their positions, when one
of its words has its length. -/
theorem oddFieldT_posVal_ne (t g g' h : G) (M : Fin 4 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((oddFieldT crd t g g' (M 0) (M 1) (M 2) (M 3)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 4 ∨ xs.length = 4) :
    posVal (OddFieldCond crd (g, g', h) t) (oddFieldPos crd) M ys xs ≠ 0 := by
  simp only [oddFieldT, List.map_cons, List.map_nil, TMove.toMove] at hk
  have hS := suppIn_cup par (suppIn_mat par (suppIn_mat par (suppIn_cap par (suppIn_delta (K := K) xs) 0
    (cfgL crd True t t (M 0))) 0 (cfgL crd True g' g (M 1))) 1 (cfgL crd True g' g (M 2))) 1
    (cfgL crd True g' g' (M 3))
  obtain ⟨h2, hE, h1, x₃, hC, -, x₂, hR, -, x₀, x₁, hL, hx⟩ := hS ys hk
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, rest⟩⟩⟩⟩ <;> simp [eraseTwo] at h2 h1
  simp [eraseTwo, insertTwo, at'] at hE hC hR hx
  subst hx
  have hrest : rest = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hrest
  obtain ⟨-, i₁, i₀, rfl, rfl, hLm⟩ := exists_of_cfgL_ne crd hL
  obtain ⟨-, j₀, i₂, rfl, rfl, hRm⟩ := exists_of_cfgL_ne crd hR
  obtain ⟨-, j₃, i₃, rfl, rfl, hCm⟩ := exists_of_cfgL_ne crd hC
  obtain ⟨-, j₂, j₁, rfl, rfl, hEm⟩ := exists_of_cfgL_ne crd hE
  refine posVal_ne_zero_iff.2 ⟨by simp [OddFieldCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [oddFieldPos, crdAt, crdIdx_crd] using hLm
  · simpa [oddFieldPos, crdAt, crdIdx_crd] using hRm
  · simpa [oddFieldPos, crdAt, crdIdx_crd] using hCm
  · simpa [oddFieldPos, crdAt, crdIdx_crd] using hEm

/-- **A nonzero entry of the program of an odd leaf** is a nonzero value of its letters at their positions, when one
of its words has its length. -/
theorem oddLeafT_posVal_ne (t g g' h : G) (M : Fin 3 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((oddLeafT crd t g (M 0) (M 1) (M 2)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 0 ∨ xs.length = 6) :
    posVal (OddLeafCond crd (g, g', h) t) (oddLeafPos crd) M ys xs ≠ 0 := by
  simp only [oddLeafT, List.map_cons, List.map_nil, TMove.toMove] at hk
  have hS := suppIn_cap par (suppIn_cap par (suppIn_cap par (suppIn_delta (K := K) xs) 0 (cfgL crd True t t (M 0))) 1
    (cfgL crd True g g (M 1))) 0 (cfgL crd True g g (M 2))
  obtain ⟨-, x₂, x₅, hC, -, x₃, x₄, hU, -, x₀, x₁, hL, hx⟩ := hS ys hk
  simp [insertTwo] at hx
  subst hx
  have hys : ys = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hys
  obtain ⟨-, i₁, i₀, rfl, rfl, hLm⟩ := exists_of_cfgL_ne crd hL
  obtain ⟨-, i₄, i₃, rfl, rfl, hUm⟩ := exists_of_cfgL_ne crd hU
  obtain ⟨-, i₅, i₂, rfl, rfl, hCm⟩ := exists_of_cfgL_ne crd hC
  refine posVal_ne_zero_iff.2 ⟨by simp [OddLeafCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [oddLeafPos, crdAt, crdIdx_crd] using hLm
  · simpa [oddLeafPos, crdAt, crdIdx_crd] using hUm
  · simpa [oddLeafPos, crdAt, crdIdx_crd] using hCm

end Kernels

/-! ## The field insertion -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of a field insertion at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem evenField_posVal_of_kern [NeZero n] (r : Fin N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.evenField r) t refs) ys xs) ≠ 0) (hlen : ys.length = 2 ∨ xs.length = 4) :
    posVal (EvenFieldCond crd (cfgTr tagTr t refs) 1) (evenFieldPos crd)
      (fun j => frCfg frL t refs (.even r j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_evenField] at hk'
  exact evenFieldT_posVal_ne crd par _ _ _ _ (fun j => frCfg frL t refs (.even r j) l) ys xs hk' hlen

/-- **The form of a field insertion from letters read off by keys** (Lemma 17.27). -/
theorem evenField_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) {kt : ℕ}
    (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1)
      (evenFieldPos crd) (fun j => frL (.even r j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ _ => EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1) (evenFieldPos crd)
    (fun v v₁ v₂ l j => frL (.even r j) v v₁ v₂ l)
    (fun t l o i => (evenField_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r t refs l
      Fr tup o i).trans (evenFieldVal_eq_posVal crd _ _ (fun j => frCfg frL t refs (.even r j) l) _ _))
    Bc hread hBc hfit
    hlaw

omit [Fintype G] in
/-- **The output condition of a field insertion from letters read off by keys.** -/
theorem evenField_out_of_keys [NeZero n] (r : Fin N) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1)
      (evenFieldPos crd) (fun j => frL (.even r j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.evenField r) (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 1 refs) :=
  lout_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.evenField r) refs Fr tup hsp
    (ρ.letter .even) (cfgTrAt tagTr 1 refs) (evenField_output ρ r) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ _ => EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1) (evenFieldPos crd)
    (fun v v₁ v₂ l j => frL (.even r j) v v₁ v₂ l) Bc (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l ι' xs hk => evenField_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par r t refs l _ xs hk
      (Or.inl (by rw [digits_trCoord, List.length_ofFn, sOf_even]))) hfit

omit [Fintype G] in
/-- **The input condition of a field insertion from letters read off by keys.** -/
theorem evenField_kill_of_keys [NeZero n] (r : Fin N) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1)
      (evenFieldPos crd) (fun j => frL (.even r j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.evenField r) (kt := kt) refs Fr
      (ρ.letter (.line r false)) (ρ.letter .even) (fun _ _ => 1) (cfgTrAt tagTr 0 refs) :=
  lkill_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.evenField r) refs Fr tup hsp
    (ρ.letter (.line r false)) (ρ.letter .even) (fun _ _ => 1) (cfgTrAt tagTr 0 refs)
    (evenField_input ρ r) (by rw [sOf_line]; norm_num) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ _ => EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1) (evenFieldPos crd)
    (fun v v₁ v₂ l j => frL (.even r j) v v₁ v₂ l) Bc (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l ιa ιb ys hk => evenField_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par r t refs l ys _ hk
      (Or.inr (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_line, sOf_even]))) hfit

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of an odd field at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem oddField_posVal_of_kern [NeZero n] (r : Fin N) (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs)
    (l : J₀) (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.oddField r b) t refs) ys xs) ≠ 0) (hlen : ys.length = 4 ∨ xs.length = 4) :
    posVal (OddFieldCond crd (cfgTrX tagTr lineR trXL (.oddF r b) t refs l) 1) (oddFieldPos crd)
      (fun j => frCfg frL t refs (.oddF r b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_oddField] at hk'
  exact oddFieldT_posVal_ne crd par _ _ _ _ (fun j => frCfg frL t refs (.oddF r b j) l) ys xs hk' hlen

/-- **The form of an odd field from letters read off by keys** (Lemma 17.27). -/
theorem oddField_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (b : Bool) {kt : ℕ}
    (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1)
      (oddFieldPos crd) (fun j => frL (.oddF r b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1) (oddFieldPos crd)
    (fun v v₁ v₂ l j => frL (.oddF r b j) v v₁ v₂ l)
    (fun t l o i => (oddField_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r b t refs
      l Fr tup o i).trans (oddFieldVal_eq_posVal crd _ _ (fun j => frCfg frL t refs (.oddF r b j) l) _ _))
    Bc hread hBc hfit
      hlaw

omit [Fintype G] in
/-- **The output condition of an odd field from letters read off by keys.** -/
theorem oddField_out_of_keys [NeZero n] (r : Fin N) (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1)
      (oddFieldPos crd) (fun j => frL (.oddF r b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddField r b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.oddF r b) 1 refs) :=
  lout_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.oddField r b) refs Fr tup hsp
    (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.oddF r b) 1 refs) (oddField_output ρ r b)
      (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1) (oddFieldPos crd)
    (fun v v₁ v₂ l j => frL (.oddF r b j) v v₁ v₂ l) Bc (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l ι' xs hk => oddField_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par r b t refs l _ xs hk
      (Or.inl (by rw [digits_trCoord, List.length_ofFn, sOf_odd]))) hfit

omit [Fintype G] in
/-- **The input condition of an odd field from letters read off by keys.** -/
theorem oddField_kill_of_keys [NeZero n] (r : Fin N) (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1)
      (oddFieldPos crd) (fun j => frL (.oddF r b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddField r b) (kt := kt) refs Fr
      (ρ.letter (.line r (!b))) (ρ.letter .even) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.oddF r b) 0 refs) :=
  lkill_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.oddField r b) refs Fr tup hsp
    (ρ.letter (.line r (!b))) (ρ.letter .even) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.oddF r b) 0 refs)
    (oddField_input ρ r b) (by rw [sOf_line]; norm_num) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ l => OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1) (oddFieldPos crd)
    (fun v v₁ v₂ l j => frL (.oddF r b j) v v₁ v₂ l) Bc (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l ιa ιb ys hk => oddField_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par r b t refs l ys _
      hk
      (Or.inr (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_line, sOf_even]))) hfit

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of an odd leaf at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem oddLeaf_posVal_of_kern [NeZero n] (r : Fin N) (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.oddLeaf r b) t refs) ys xs) ≠ 0) (hlen : ys.length = 0 ∨ xs.length = 6) :
    posVal (OddLeafCond crd (cfgTrX tagTr lineR trXL (.leaf r b) t refs l) 1) (oddLeafPos crd)
      (fun j => frCfg frL t refs (.leaf r b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_oddLeaf] at hk'
  exact oddLeafT_posVal_ne crd par _ _ _ _ (fun j => frCfg frL t refs (.leaf r b j) l) ys xs hk' hlen

/-- **The form of an odd leaf from letters read off by keys** (Lemma 17.27). -/
theorem oddLeaf_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (b : Bool) {kt : ℕ}
    (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) (v, v₁, v₂)) 1)
      (oddLeafPos crd) (fun j => frL (.leaf r b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) (v, v₁, v₂)) 1) (oddLeafPos crd)
    (fun v v₁ v₂ l j => frL (.leaf r b j) v v₁ v₂ l)
    (fun t l o i => (oddLeaf_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r b t refs l
      Fr tup o i).trans (oddLeafVal_eq_posVal crd _ _ (fun j => frCfg frL t refs (.leaf r b j) l) _ _))
    Bc hread hBc hfit
      hlaw

omit [Fintype G] in
/-- **The input condition of an odd leaf from letters read off by keys.** -/
theorem oddLeaf_kill_of_keys [NeZero n] (r : Fin N) (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) (v, v₁, v₂)) 1)
      (oddLeafPos crd) (fun j => frL (.leaf r b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddLeaf r b) (kt := kt) refs Fr
      (ρ.letter (.line r b)) (ρ.letter (.odd b)) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.leaf r b) 0 refs) :=
  lkill_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.oddLeaf r b) refs Fr tup hsp
    (ρ.letter (.line r b)) (ρ.letter (.odd b)) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.leaf r b) 0 refs)
    (oddLeaf_input ρ r b) (by rw [sOf_line]; norm_num) (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) (v, v₁, v₂)) 1) (oddLeafPos crd)
    (fun v v₁ v₂ l j => frL (.leaf r b j) v v₁ v₂ l) Bc (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l ιa ιb ys hk => oddLeaf_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par r b t refs l ys _ hk
      (Or.inr (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_line, sOf_odd]))) hfit

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
