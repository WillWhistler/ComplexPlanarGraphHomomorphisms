module

public import SymPlGH.Evaluation.Odd.Record.QueryPerimeter
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.Wire.WireWindow

/-!
# The wires of a placement, entry by entry

See Section 15.

The entries of the wires of a placement moving along a word (`chainEntry`) at a first letter are those of the step at
that letter, the `R` line carried past the letter by its passage (`stepEntry`), contracted with those along the rest of
the word over a window of two `R` indices and the coordinates of the remaining wires (`chainEntry_cons_true`,
`chainEntry_cons_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

namespace RecordDatum

/-- The entries of a recast opened map at the unit. -/
theorem atUnit_ocast_apply {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v)
    (p : R.Reg × WordIdx R.letterDim v') (q : R.Reg × WordIdx R.letterDim u') :
    atUnit (R.regAlgebra laws) (ocast R hu hv f) p q =
      atUnit (R.regAlgebra laws) f (p.1, cast (congrArg (WordIdx R.letterDim) hv.symm) p.2)
        (q.1, cast (congrArg (WordIdx R.letterDim) hu.symm) q.2) := by
  subst hu hv
  rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (laws : R.Laws) in
/-- **The entry of one step of the wires at a letter** `c`: the `R` line carried past `c` by its passage and cut at
`(s₂, σ)`, then the step `g` from the wires `win` and the letter to the letter and the wires `wout`. -/
def stepEntry {c : Fin R.letters} {win wout : List (Fin R.letters)} (g : R.OMap (win ++ [c]) ([c] ++ wout))
    (r₁ : R.Reg) (xa : Fin (R.letterDim c)) (r₂ : R.Reg) (w : WordIdx R.letterDim win) (ya : Fin (R.letterDim c))
    (s₂ σ : R.Reg) (w' : WordIdx R.letterDim wout) : L.K :=
  ∑ y₁ : WordIdx R.letterDim [c], ∑ r₃ : R.Reg, ∑ ka : WordIdx R.letterDim [c],
    (wordPassage (R.refPassage laws) [c]).cinv (r₁, (xa, ())) (y₁, s₂) *
      (wordPassage (R.refPassage laws) [c]).c (y₁, σ) (r₃, ka) *
        atUnit (R.regAlgebra laws) g (r₃, (appendEquiv R.letterDim [c] wout).symm (ka, w'))
          (r₂, (appendEquiv R.letterDim win [c]).symm (w, (ya, ())))

/-- The coordinates of `W₁ (c u)` at `(w, (ya, y))`, recast to `(W₁ c) u`, are `((w, ya), y)`. -/
theorem cast_appendEquiv_assoc {n : ℕ} (dim : Fin n → ℕ) (W₁ : List (Fin n)) (c : Fin n) (u : List (Fin n))
    {α : Type} (h : α = WordIdx dim ((W₁ ++ [c]) ++ u)) (w : WordIdx dim W₁) (ya : Fin (dim c))
    (y : WordIdx dim u) (z : α) (hz : HEq z ((appendEquiv dim W₁ (c :: u)).symm (w, (ya, y)))) :
    cast h z = (appendEquiv dim (W₁ ++ [c]) u).symm ((appendEquiv dim W₁ [c]).symm (w, (ya, ())), y) := by
  subst h
  have e := appendEquiv_cast_assoc_split dim W₁ [c] u w (ya, ()) y
  rw [cast_eq, ← e, Equiv.symm_apply_apply]
  exact eq_of_heq (hz.trans (cast_heq _ _).symm)

/-- **A reordering of a window contraction**: the sums of a contraction over two `R` indices, the coordinates of a
letter and of the wires, and those of the passage. -/
theorem sum_window_reorder {K : Type} [CommRing K] {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype ζ] (A : δ → ζ → K) (H : ζ → ε → γ → K) (C : δ → ε → α → β → K)
    (G : α → β → γ → K) :
    ∑ r : α, ∑ k : β, ∑ w : γ, (∑ y : δ, ∑ σ : ε, ∑ s : ζ, A y s * H s σ w * C y σ r k) * G r k w =
      ∑ s : ζ, ∑ σ : ε, ∑ w : γ, (∑ y : δ, ∑ r : α, ∑ k : β, A y s * C y σ r k * G r k w) * H s σ w := by
  have hL : ∑ r : α, ∑ k : β, ∑ w : γ, (∑ y : δ, ∑ σ : ε, ∑ s : ζ, A y s * H s σ w * C y σ r k) * G r k w =
      ∑ t : α × β × γ × δ × ε × ζ, A t.2.2.2.1 t.2.2.2.2.2 * H t.2.2.2.2.2 t.2.2.2.2.1 t.2.2.1 *
        C t.2.2.2.1 t.2.2.2.2.1 t.1 t.2.1 * G t.1 t.2.1 t.2.2.1 := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
  have hR : ∑ s : ζ, ∑ σ : ε, ∑ w : γ, (∑ y : δ, ∑ r : α, ∑ k : β, A y s * C y σ r k * G r k w) * H s σ w =
      ∑ t : ζ × ε × γ × δ × α × β, A t.2.2.2.1 t.1 * C t.2.2.2.1 t.2.1 t.2.2.2.2.1 t.2.2.2.2.2 *
        G t.2.2.2.2.1 t.2.2.2.2.2 t.2.2.1 * H t.1 t.2.1 t.2.2.1 := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
  rw [hL, hR]
  let e : α × β × γ × δ × ε × ζ ≃ ζ × ε × γ × δ × α × β :=
    { toFun := fun t => (t.2.2.2.2.2, t.2.2.2.2.1, t.2.2.1, t.2.2.2.1, t.1, t.2.1)
      invFun := fun t => (t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.1, t.2.2.2.1, t.2.1, t.1)
      left_inv := fun t => rfl
      right_inv := fun t => rfl }
  refine Fintype.sum_equiv e _ _ fun t => ?_
  show _ = A t.2.2.2.1 t.2.2.2.2.2 * C t.2.2.2.1 t.2.2.2.2.1 t.1 t.2.1 * G t.1 t.2.1 t.2.2.1 *
    H t.2.2.2.2.2 t.2.2.2.2.1 t.2.2.1
  ring

variable (laws : R.Laws) in
/-- The entries of `1_c ⊗ h` at split coordinates: the `R` line carried past `c` by its passage, `h` read between. -/
theorem atUnit_oid_otensor_split {c : Fin R.letters} {wout u : List (Fin R.letters)} (h : R.OMap (wout ++ u) u)
    (r₁ : R.Reg) (xa : Fin (R.letterDim c)) (x : WordIdx R.letterDim u) (r₃ : R.Reg) (ka : WordIdx R.letterDim [c])
    (w' : WordIdx R.letterDim wout) (y' : WordIdx R.letterDim u) :
    atUnit (R.regAlgebra laws) (otensor laws (oid laws [c]) h) (r₁, (appendEquiv R.letterDim [c] u).symm ((xa, ()), x))
        (r₃, (appendEquiv R.letterDim [c] (wout ++ u)).symm (ka, (appendEquiv R.letterDim wout u).symm (w', y'))) =
      ∑ y₁ : WordIdx R.letterDim [c], ∑ σ : R.Reg, ∑ s₂ : R.Reg,
        (wordPassage (R.refPassage laws) [c]).cinv (r₁, (xa, ())) (y₁, s₂) *
          atUnit (R.regAlgebra laws) h (s₂, x) (σ, (appendEquiv R.letterDim wout u).symm (w', y')) *
            (wordPassage (R.refPassage laws) [c]).c (y₁, σ) (r₃, ka) := by
  rw [atUnit_otensor]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, tensorConj,
    Matrix.of_apply, Equiv.apply_symm_apply]
  rw [atUnit_oid_one, Matrix.one_mul]

variable (laws : R.Laws) in
/-- The entries of a step beside the identity of the rest of the word, at split coordinates. -/
theorem atUnit_step_otensor_split {c : Fin R.letters} {win wout u : List (Fin R.letters)}
    (g : R.OMap (win ++ [c]) ([c] ++ wout)) (r₃ : R.Reg) (ka : WordIdx R.letterDim [c])
    (w' : WordIdx R.letterDim wout) (y' : WordIdx R.letterDim u) (r₂ : R.Reg) (w : WordIdx R.letterDim win)
    (ya : Fin (R.letterDim c)) (y : WordIdx R.letterDim u) :
    atUnit (R.regAlgebra laws) (ocast R rfl (List.append_assoc [c] wout u) (otensor laws g (oid laws u)))
        (r₃, (appendEquiv R.letterDim [c] (wout ++ u)).symm (ka, (appendEquiv R.letterDim wout u).symm (w', y')))
        (r₂, (appendEquiv R.letterDim (win ++ [c]) u).symm ((appendEquiv R.letterDim win [c]).symm (w, (ya, ())), y)) =
      atUnit (R.regAlgebra laws) g (r₃, (appendEquiv R.letterDim [c] wout).symm (ka, w'))
          (r₂, (appendEquiv R.letterDim win [c]).symm (w, (ya, ()))) *
        if y' = y then 1 else 0 := by
  rw [atUnit_ocast_apply, atUnit_otensor_oid, appendEquiv_cast_assoc_split]
  simp only [cast_eq, Equiv.apply_symm_apply]

variable (laws : R.Laws) in
/-- **One step of the wires, entry by entry**: the composite of a step `g` at a letter `c` (beside the identity of the
rest `u` of the word) with a map `h` of the remaining wires and `u` (beside the identity of `c`) has, at the input
coordinates `(w, ya, y)`, the entries of the step contracted with those of `h` over the window `(s₂, σ, w')`. -/
theorem atUnit_step_comp {c : Fin R.letters} {win wout u : List (Fin R.letters)}
    (g : R.OMap (win ++ [c]) ([c] ++ wout)) (h : R.OMap (wout ++ u) u) (r₁ : R.Reg) (xa : Fin (R.letterDim c))
    (x : WordIdx R.letterDim u) (r₂ : R.Reg) (w : WordIdx R.letterDim win) (ya : Fin (R.letterDim c))
    (y : WordIdx R.letterDim u) :
    atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws [c]) h)
        (ocast R rfl (List.append_assoc [c] wout u) (otensor laws g (oid laws u))))
        (r₁, (appendEquiv R.letterDim [c] u).symm ((xa, ()), x))
        (r₂, (appendEquiv R.letterDim (win ++ [c]) u).symm ((appendEquiv R.letterDim win [c]).symm (w, (ya, ())), y)) =
      ∑ s₂ : R.Reg, ∑ σ : R.Reg, ∑ w' : WordIdx R.letterDim wout,
        stepEntry laws g r₁ xa r₂ w ya s₂ σ w' *
          atUnit (R.regAlgebra laws) h (s₂, x) (σ, (appendEquiv R.letterDim wout u).symm (w', y)) := by
  have hk : ∀ F : WordIdx R.letterDim ([c] ++ (wout ++ u)) → L.K, ∑ k, F k =
      ∑ ka : WordIdx R.letterDim [c], ∑ w' : WordIdx R.letterDim wout, ∑ y' : WordIdx R.letterDim u,
        F ((appendEquiv R.letterDim [c] (wout ++ u)).symm (ka, (appendEquiv R.letterDim wout u).symm (w', y'))) := by
    intro F
    rw [← (appendEquiv R.letterDim [c] (wout ++ u)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ka _ => ?_
    rw [← (appendEquiv R.letterDim wout u).symm.sum_comp, Fintype.sum_prod_type]
  calc _ = ∑ r₃ : R.Reg, ∑ ka : WordIdx R.letterDim [c], ∑ w' : WordIdx R.letterDim wout,
        ∑ y' : WordIdx R.letterDim u,
          (∑ y₁ : WordIdx R.letterDim [c], ∑ σ : R.Reg, ∑ s₂ : R.Reg,
            (wordPassage (R.refPassage laws) [c]).cinv (r₁, (xa, ())) (y₁, s₂) *
              atUnit (R.regAlgebra laws) h (s₂, x) (σ, (appendEquiv R.letterDim wout u).symm (w', y')) *
                (wordPassage (R.refPassage laws) [c]).c (y₁, σ) (r₃, ka)) *
          (atUnit (R.regAlgebra laws) g (r₃, (appendEquiv R.letterDim [c] wout).symm (ka, w'))
              (r₂, (appendEquiv R.letterDim win [c]).symm (w, (ya, ()))) *
            if y' = y then 1 else 0) := by
        rw [atUnit_ocomp, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₃ _ => ?_
        rw [hk]
        refine Finset.sum_congr rfl fun ka _ => Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [atUnit_oid_otensor_split, atUnit_step_otensor_split]
    _ = ∑ r₃ : R.Reg, ∑ ka : WordIdx R.letterDim [c], ∑ w' : WordIdx R.letterDim wout,
          (∑ y₁ : WordIdx R.letterDim [c], ∑ σ : R.Reg, ∑ s₂ : R.Reg,
            (wordPassage (R.refPassage laws) [c]).cinv (r₁, (xa, ())) (y₁, s₂) *
              atUnit (R.regAlgebra laws) h (s₂, x) (σ, (appendEquiv R.letterDim wout u).symm (w', y)) *
                (wordPassage (R.refPassage laws) [c]).c (y₁, σ) (r₃, ka)) *
          atUnit (R.regAlgebra laws) g (r₃, (appendEquiv R.letterDim [c] wout).symm (ka, w'))
            (r₂, (appendEquiv R.letterDim win [c]).symm (w, (ya, ()))) := by
        refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun ka _ => Finset.sum_congr rfl fun w' _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        unfold stepEntry
        exact sum_window_reorder (fun y₁ s₂ => (wordPassage (R.refPassage laws) [c]).cinv (r₁, (xa, ())) (y₁, s₂))
          (fun s₂ σ w' => atUnit (R.regAlgebra laws) h (s₂, x) (σ, (appendEquiv R.letterDim wout u).symm (w', y)))
          (fun y₁ σ r₃ ka => (wordPassage (R.refPassage laws) [c]).c (y₁, σ) (r₃, ka))
          (fun r₃ ka w' => atUnit (R.regAlgebra laws) g (r₃, (appendEquiv R.letterDim [c] wout).symm (ka, w'))
            (r₂, (appendEquiv R.letterDim win [c]).symm (w, (ya, ()))))

namespace WholeLifts

variable {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

variable (W Ch) in
/-- **The entries of the wires of a placement along a word**: at the `R` index `r₁` and the coordinates `x` of the
output, the `R` index `r₂`, the coordinates `w` of the wires and `y` of the word of the input. -/
def chainEntry (U : List (Fin V.pieces)) (m : List Bool) (r₁ : R.Reg) (x : WordIdx R.letterDim (U.map V.base))
    (r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)))
    (y : WordIdx R.letterDim (U.map V.base)) : L.K :=
  atUnit (R.regAlgebra laws) (W.wchain proj pass Ch U m) (r₁, x)
    (r₂, (appendEquiv R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)) (U.map V.base)).symm (w, y))

/-- **The wires at a marked first letter, entry by entry** (Section 15): the step delivering the first wire,
contracted with the wires along the rest of the word over the window of two `R` indices and the remaining wires. -/
theorem chainEntry_cons_true (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (a : Fin V.pieces) (U : List (Fin V.pieces)) (m : List Bool) (r₁ : R.Reg) (xa : Fin (R.letterDim (V.base a)))
    (x : WordIdx R.letterDim (U.map V.base)) (r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword (Ch.ty a :: (maskW (V.gensWith proj pass) U m).map Ch.ty)))
    (ya : Fin (R.letterDim (V.base a))) (y : WordIdx R.letterDim (U.map V.base)) :
    W.chainEntry Ch (a :: U) (true :: m) r₁ (xa, x) r₂ w (ya, y) =
      ∑ s₂ : R.Reg, ∑ σ : R.Reg, ∑ w' : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)),
        stepEntry laws (W.wstepT Ch a ((maskW (V.gensWith proj pass) U m).map Ch.ty)) r₁ xa r₂ w ya s₂ σ w' *
          W.chainEntry Ch U m s₂ x σ w' y := by
  unfold chainEntry
  show atUnit (R.regAlgebra laws) (W.wchain proj pass Ch (a :: U) (true :: m)) (r₁, (xa, x))
    (r₂, (appendEquiv R.letterDim (W.wword (Ch.ty a :: (maskW (V.gensWith proj pass) U m).map Ch.ty))
      (V.base a :: U.map V.base)).symm (w, (ya, y))) = _
  rw [wchain_cons_true hW hC hR hrb hri snake a U m, atUnit_ocast_apply]
  simp only [cast_eq]
  refine (congrArg (fun q => atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws [V.base a])
      (W.wchain proj pass Ch U m)) (ocast R rfl (List.append_assoc _ _ _) (otensor laws
        (W.wstepT Ch a ((maskW (V.gensWith proj pass) U m).map Ch.ty)) (oid laws (U.map V.base)))))
      (r₁, (xa, x)) (r₂, q))
    (cast_appendEquiv_assoc R.letterDim _ (V.base a) (U.map V.base) _ w ya y _ HEq.rfl)).trans ?_
  exact atUnit_step_comp laws _ _ r₁ xa x r₂ w ya y

/-- **The wires at an unmarked first letter, entry by entry** (Section 15). -/
theorem chainEntry_cons_false (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (a : Fin V.pieces) (U : List (Fin V.pieces)) (m : List Bool) (r₁ : R.Reg) (xa : Fin (R.letterDim (V.base a)))
    (x : WordIdx R.letterDim (U.map V.base)) (r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)))
    (ya : Fin (R.letterDim (V.base a))) (y : WordIdx R.letterDim (U.map V.base)) :
    W.chainEntry Ch (a :: U) (false :: m) r₁ (xa, x) r₂ w (ya, y) =
      ∑ s₂ : R.Reg, ∑ σ : R.Reg, ∑ w' : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)),
        stepEntry laws (W.wstepF Ch a ((maskW (V.gensWith proj pass) U m).map Ch.ty)) r₁ xa r₂ w ya s₂ σ w' *
          W.chainEntry Ch U m s₂ x σ w' y := by
  unfold chainEntry
  show atUnit (R.regAlgebra laws) (W.wchain proj pass Ch (a :: U) (false :: m)) (r₁, (xa, x))
    (r₂, (appendEquiv R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty))
      (V.base a :: U.map V.base)).symm (w, (ya, y))) = _
  rw [wchain_cons_false hW hC hR hrb hri snake a U m, atUnit_ocast_apply]
  simp only [cast_eq]
  refine (congrArg (fun q => atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws [V.base a])
      (W.wchain proj pass Ch U m)) (ocast R rfl (List.append_assoc _ _ _) (otensor laws
        (W.wstepF Ch a ((maskW (V.gensWith proj pass) U m).map Ch.ty)) (oid laws (U.map V.base)))))
      (r₁, (xa, x)) (r₂, q))
    (cast_appendEquiv_assoc R.letterDim _ (V.base a) (U.map V.base) _ w ya y _ HEq.rfl)).trans ?_
  exact atUnit_step_comp laws _ _ r₁ xa x r₂ w ya y

/-- **The wires along the empty word** are the identity of the `R` line. -/
theorem chainEntry_nil (hW : W.Laws) (m : List Bool) (r₁ r₂ : R.Reg)
    (x : WordIdx R.letterDim (([] : List (Fin V.pieces)).map V.base))
    (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) [] m).map Ch.ty)))
    (y : WordIdx R.letterDim (([] : List (Fin V.pieces)).map V.base)) :
    W.chainEntry Ch [] m r₁ x r₂ w y = if r₁ = r₂ then 1 else 0 := by
  have hP := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.placeDR (V.gensWith proj pass) Ch.ty [] m)
  have e : W.wchain proj pass Ch [] m = oid laws [] := by
    unfold wchain
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ((heq_wactW_nil _ _ (obimod_ocast _ _ hP)).trans ((heq_ocast _ _ _).trans ?_))
    show HEq (ocut R R.unit (W.projWord [])) (oid laws [])
    rw [ocut_unit laws]
    rfl
  have h2 : ∀ (p q : R.Reg × WordIdx R.letterDim ([] : List (Fin R.letters))),
      atUnit (R.regAlgebra laws) (oid laws ([] : List (Fin R.letters))) p q = if p.1 = q.1 then 1 else 0 := by
    intro p q
    rw [atUnit_oid_one, Matrix.one_apply]
    exact if_congr ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩ rfl rfl
  unfold chainEntry
  rw [e]
  exact h2 _ _

/-- **The entries of the action of a placed state** (Section 15): the cut at `z` on the `R` line,
then the wires along the word read from the state `s` of the marked letters at the input. -/
theorem atUnit_ocut_wchain (z : R.Reg → L.K) (U : List (Fin V.pieces)) (m : List Bool)
    (s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty))) (r : R.Reg)
    (x : WordIdx R.letterDim (U.map V.base)) (r' : R.Reg) (y : WordIdx R.letterDim (U.map V.base)) :
    atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (W.wchain proj pass Ch U m) (otensor laws s (oid laws (U.map
        V.base)))))
        (r, x) (r', y) =
      ∑ r₁ : R.Reg, R.leftMul z r r₁ * ∑ r₂ : R.Reg,
        ∑ w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)),
          W.chainEntry Ch U m r₁ x r₂ w y * atUnit (R.regAlgebra laws) s (r₂, w) (r', ()) := by
  calc _ = ∑ r₁ : R.Reg, R.leftMul z r r₁ * atUnit (R.regAlgebra laws)
        (ocomp laws (W.wchain proj pass Ch U m) (otensor laws s (oid laws (U.map V.base)))) (r₁, x) (r', y) := by
        rw [atUnit_ocut, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
        · intro x' _ hx'
          rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hx'), mul_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ x) h
    _ = _ := by
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        rw [atUnit_ocomp, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [← (appendEquiv R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty))
          (U.map V.base)).symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single y]
        · unfold chainEntry
          congr 1
          simp only [atUnit_otensor_oid, Equiv.apply_symm_apply]
          show atUnit (R.regAlgebra laws) s (r₂, w) (r', ()) * (if y = y then 1 else 0) = _
          rw [ite_eq_left rfl, mul_one]
        · intro y' _ hy'
          simp only [atUnit_otensor_oid, Equiv.apply_symm_apply]
          show _ * (atUnit (R.regAlgebra laws) s (r₂, w) (r', ()) * (if y' = y then 1 else 0)) = 0
          rw [ite_eq_right hy', mul_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ y) h

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
