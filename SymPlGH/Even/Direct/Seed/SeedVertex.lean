module

public import SymPlGH.Even.Direct.Seed.SeedTailValue
public import SymPlGH.Even.Direct.LiveMap

/-!
# The vertex gadget of the seed and its value

Lemmas 14.3, 14.21 and 14.23 (the state after Lemma 14.20). At a vertex `v` of
the shore `s` with black darts `i_0, …, i_(m-1)` in rotation order the seed writes:

* the COPY node of `v`, whose legs are the roots of the stems of its corners (the stem of `i_0`
  bare, its root being the corner leg);
* the corner of `i_0`, followed on its host path by the **fringe leaf** of `v`: the decoder
  `k'_f` of Lemma 14.21 (the decoder at the vertex, moved from the top of the COPY trunk to the host
  path by `P_x j_L(k z) = (k z)_x P_x`) and its corner coupon;
* the completed vertex state on the string of grade `m` and the input word of the decoder;
* the tail (`tailNodes`): junctions at the white angles and strips on the stems of
  `i_1, …, i_(m-1)`.

`gadget_value`: summed over its internal ribbons the gadget is
`∑_x c · f(x) · γ(x)^m · (corner of i_0 at x) · ∏_(k ≥ 1) [leg of i_k = x] · ∏ v_(C(x))^(-1)(drops)`,
the vertex tensor `X_v` of Lemma 14.13 with the decoder of Lemma 14.21, up to the host product with the
corner of `i_0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')

/-- The input factor of a corner of the shore `s` at the colour `x` on the host index `a`
(`P_x = e_x e_xᵀ`, `Q_y = q⁻¹ H_(·y) H_(·y)^*`). -/
def cornerIn (s : Bool) (x a : ℕ) : K' := if s then (T.q : K')⁻¹ * natEntry T.H a x else if a = x then 1 else 0

/-- The output factor of a corner. -/
def cornerOut (s : Bool) (x b : ℕ) : K' := if s then star (natEntry T.H b x) else if b = x then 1 else 0

variable (ws : WordProgram) (word : ℕ → Word)

/-- The tensor of a corner node whose leg and host ribbons carry the single colours `x`, `a` and
    `b` is `cornerIn s x a * cornerOut s x b`. -/
theorem vertexTensor_corner (s : Bool) (c : ℕ → List ℕ) (leg hin hout x a b : ℕ) (hx : c leg = [x])
    (ha : c hin = [a]) (hb : c hout = [b]) :
    vertexTensor T.alphabet ws word c (cornerNode (T.L.corner s) leg hin hout) = cornerIn T s x a * cornerOut T s x b := by
  cases s
  · simp only [PhysicalLabels.corner,Bool.false_eq_true,↓reduceIte]
    rw [T.vertexTensor_P,hx,ha,hb]
    simp [cornerPEntry,cornerIn,cornerOut]
  · simp only [PhysicalLabels.corner,↓reduceIte]
    rw [T.vertexTensor_Q,hx,ha,hb]
    simp [cornerQEntry,cornerIn,cornerOut,mul_assoc]

/-- **Two corners of one shore in a row** (Lemma 14.7 at a leaf): the host product `P_x P_a` is
`[a = x] P_x`, and `Q_x Q_a = [a = x] Q_x`. -/
theorem corner_overlap_same (qne : (T.q : K') ≠ 0) (s : Bool) (x a : ℕ) (hx : x < T.q) (ha : a < T.q) :
    ∑ h : Fin T.q, cornerOut T s x h.val * cornerIn T s a h.val = if a = x then 1 else 0 := by
  cases s
  · simp only [cornerOut,cornerIn,Bool.false_eq_true,↓reduceIte,ite_mul,one_mul,zero_mul]
    rw [sum_fin_eq_ite x (fun h => if h = a then (1 : K') else 0)]
    simp [hx,eq_comm]
  · simp only [cornerOut,cornerIn,↓reduceIte]
    have orth := T.column_orth x a hx ha
    calc ∑ h : Fin T.q, star (natEntry T.H h.val x) * ((T.q : K')⁻¹ * natEntry T.H h.val a)
        = (T.q : K')⁻¹ * ∑ h : Fin T.q, star (natEntry T.H h.val x) * natEntry T.H h.val a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = if a = x then 1 else 0 := by
          rw [orth]
          by_cases h : x = a
          · subst h; simp [qne]
          · simp [h,Ne.symm h]

variable {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The vertex state node: the owner recipe of the completed vertex state on
`[piece of i_0, decoder input]`, both sent by it and read flagged. -/
def vstateNode (recipe : Expr) (piece input : ℕ) : MacroVertex := (.inr recipe,[(piece,true),(input,true)])

/-- **The vertex gadget** of the state `n` of the shore `s` at the vertex with black darts
`i_0 :: ds`, the corner of `i_0` reading the host ribbon `hin`. -/
def gadgetNodes (s : Bool) (n i0 : ℕ) (ds : List ℕ) (hin : ℕ) : List MacroVertex :=
  cornerNode (T.L.corner s) (nm 4 i0) hin (nm 8 i0) ::
    cornerNode (T.L.corner s) (nm 5 i0) (nm 8 i0) (nm 7 i0) ::
      decoderNode (E.dec s n) (nm 6 i0) (nm 5 i0) ::
        vstateNode (E.vnode s n) (nm 0 i0) (nm 6 i0) ::
          copyNode T.L (nm 4 i0 :: ds.map (nm 3)) ::
            tailNodes T E s nm (gradeOf E.N (ds.length + 1)) i0 ds

/-- The ribbons summed inside the gadget. -/
def gadgetInternal (i0 : ℕ) (ds : List ℕ) : List ℕ :=
  nm 4 i0 :: (ds.map (nm 3) ++ (nm 8 i0 :: nm 5 i0 :: (tailInternal nm i0 ds ++ [nm 6 i0])))

/-- The tensor of a vertex state node is the value of its recipe. -/
theorem vertexTensor_vstate (c : ℕ → List ℕ) (recipe : Expr) (piece input : ℕ) :
    vertexTensor T.alphabet ws word c (vstateNode recipe piece input) =
      recipe.eval T.alphabet ws ((c piece).reverse ++ (c input).reverse) [] := by
  simp [vertexTensor,vstateNode,portColour]

/-- The tensor of a decoder node is its coupon. -/
theorem vertexTensor_decoderNode (c : ℕ → List ℕ) (label input leg : ℕ) :
    vertexTensor T.alphabet ws word c (decoderNode label input leg) =
      T.alphabet.coupon label [] (word input ++ word leg) (c input ++ c leg) [] := by
  simp [vertexTensor,decoderNode,portWord,portColour]

end SymPlGH.Record.Direct
