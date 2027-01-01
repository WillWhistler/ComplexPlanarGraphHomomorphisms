module

public import SymPlGH.Decision.Even.Exist.CertFrameTable
public import SymPlGH.Decision.Even.Exist.CertFrameOK
public import SymPlGH.Decision.Even.Exist.EntranceLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The entrance of an even certificate at its frame

Theorem 42.1, test 1, and Theorem 42.2 (the construction at FRT), at the frame of the certificate: the string of a
shore and a grade is the whole letter `xs s j` of the frame, whose word is the string of the entrance coupons. The
class vector slots hold `γ(i)^j` times the costate entries (`vecM`) and their transposes (`vecTM`), the edge slot holds
the edge coupon divided by its constant (`edgeM`), the gauges and the constants hold one, and `ζ` its value. At every
assignment agreeing with these slots the entrance is filled (`entFill_frame`), the transposed class vectors are the
transposes (`trans_frame`), and the laws of `ζ` pass from the Hadamard slot to the shape (`zeta_frame`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace CertFrame

variable (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field) (F : CertFrame)

/-- **The class vector slot** of a shore and a grade: `γ(i)^j` times the costate entries. -/
def vecM (sh : Bool) (j : ℕ) : FM := fun y i =>
  E.K.complexEmbedding (ent.gauge sh i) ^ j *
    E.K.complexEmbedding (ent.vec sh j i (unflat (dimsOf E.dim (ent.str sh j)) y))

/-- The transposed class vector slot. -/
def vecTM (sh : Bool) (j : ℕ) : FM := fun i y => vecM ent sh j y i

/-- **The edge slot**: the edge coupon divided by its constant. -/
def edgeM : FM := fun r _ =>
  E.K.complexEmbedding (ent.edge.eval (I.replayTable FD typing).alphabet ent.fixedWords
    (unflat (dimsOf E.dim (ent.str true 1)) (r / F.dimL (F.xs false 1)) ++
      unflat (dimsOf E.dim (ent.str false 1)) (r % F.dimL (F.xs false 1))) []) /
    E.K.complexEmbedding (E.ι ent.econst)

/-- **The frame fits the entrance**: its grades are those of the coupons and its strings are the whole letters of
the strings of the coupons. -/
structure EntFit (wl : ℕ → Word) : Prop where
  N : F.N = ent.N
  str : ∀ sh j, 1 ≤ j → j ≤ F.N → wl (F.xs sh j) = ent.str sh j

/-- **The matrices of the entrance.** -/
structure EntMats (M : SlotName → FM) (z : ℂ) : Prop where
  vec : ∀ sh j, M (.vec sh j) = vecM ent sh j
  vecT : ∀ sh j, M (.vecT sh j) = vecTM ent sh j
  edge : M .edge = edgeM ent F
  ones : M .ones = fun _ _ => 1
  one : M .one = fun _ _ => 1
  zeta : M .zeta = fun _ _ => z

variable {ent F} {wl : ℕ → Word} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM} {z : ℂ}

/-- **The entrance is filled** at every assignment agreeing with the slots. -/
theorem entFill_frame (TM : TableMats E wl M) (EF : EntFit ent F wl) (EM : EntMats ent F M z)
    (hx : ∀ sh j, 1 ≤ j → j ≤ F.N → F.xs sh j < F.nL) (hag : F.Agrees ex F.lay M M') :
    EntFill I FD typing ent wl F.xs (F.parts.shapeWith ex) F.lay F.roles F.entRoles M' where
  N := by rw [lay_N, EF.N]
  len := fun sh => by rw [ent_strings, length_strings, lay_N]
  word := by
    intro sh j h1 hj
    rw [lay_N] at hj
    rw [F.ent_str h1 hj, length_letters]
    exact ⟨rfl, hx sh j h1 hj, EF.str sh j h1 hj⟩
  vec := by
    intro sh j h1 hj y hy i hi
    rw [lay_N] at hj
    rw [F.ent_str h1 hj]
    have hm := (mem_strs (F := F) (sh := sh) h1 hj).1
    rw [F.aug_pos_entry ex hag hm (by
        show y < strDim F.roles ([(F.xs sh j, false)], 0, 0)
        rw [strDim_roles, wd_single, ← roles_dim]; exact hy) (by rw [lay_P] at hi; exact hi)]
    show M (.vec sh j) y i = _
    rw [EM.vec]
    rfl
  gauge := by
    intro sh x hx'
    rw [ent_gauge, F.aug_pos_entry ex hag mem_ones (by rw [lay_P] at hx'; exact hx') Nat.zero_lt_one]
    show M .ones x 0 = 1
    rw [EM.ones]
  edge := by
    intro a ha b hb
    have h1 : (1 : ℕ) ≤ 1 := le_rfl
    have hN : 1 ≤ F.N := by rw [EF.N]; exact ent.N_pos
    have hdf : F.roles.dim (F.xs false 1) = F.dimL (F.xs false 1) := by rw [roles_dim]
    rw [hdf] at hb ⊢
    rw [roles_dim] at ha
    rw [ent_edge, F.aug_pos_entry ex hag mem_edge (by
        show a * F.dimL (F.xs false 1) + b < wdim F.roles F.edgeW
        rw [wdim_roles]
        simp only [wd, dimsOf, edgeW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        nlinarith) Nat.zero_lt_one]
    show M .edge _ 0 = _
    rw [EM.edge, edgeM]
    have hpos : 0 < F.dimL (F.xs false 1) := by omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hb]
  econst := by
    rw [ent_econst, F.aug_pos_entry ex hag mem_one Nat.zero_lt_one Nat.zero_lt_one]
    show M .one 0 0 = 1
    rw [EM.one]
  einv := by
    rw [ent_einv, F.aug_pos_entry ex hag mem_one Nat.zero_lt_one Nat.zero_lt_one]
    show M .one 0 0 = 1
    rw [EM.one]
  hslot := fun x hx' y hy => F.hslot_frame ex TM hag hx' hy

/-- **The transposed class vectors are the transposes** of the class vectors. -/
theorem trans_frame (EM : EntMats ent F M z) (hag : F.Agrees ex F.lay M M') :
    ∀ sh, ∀ S ∈ F.entRoles.strings sh, ∀ a < strDim F.roles S, ∀ i < F.lay.P,
      (evenAug (F.parts.shapeWith ex) F.lay).mat M' S.2.2 i a =
        (evenAug (F.parts.shapeWith ex) F.lay).mat M' S.2.1 a i := by
  intro sh S hS a ha i hi
  rw [ent_strings, strings, List.mem_map] at hS
  obtain ⟨j, hj, rfl⟩ := hS
  have hj' := List.mem_range.1 hj
  have hm := mem_strs (F := F) (sh := sh) (j := j + 1) (by omega) (by omega)
  rw [lay_P] at hi
  rw [F.aug_pos_entry ex hag hm.2.1 hi ha, F.aug_pos_entry ex hag hm.1 ha hi]
  show M (.vecT sh (j + 1)) i a = M (.vec sh (j + 1)) a i
  rw [EM.vecT, EM.vec]
  rfl

/-- **The laws of `ζ` at the shape** from the laws of the value of `ζ` and the block of the datum. -/
theorem zeta_frame (TM : TableMats E wl M) (EM : EntMats ent F M z)
    (hag : F.Agrees ex F.lay M M') {t n : ℕ} {cExp : List (List ℕ)}
    (hz : ZetaLaws t n F.q cExp z (hadM E)) :
    ZetaLaws t n F.lay.P cExp ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.entRoles.zslot 0 0)
      ((evenAug (F.parts.shapeWith ex) F.lay).mat M' F.roles.hslot) := by
  have hz0 : (evenAug (F.parts.shapeWith ex) F.lay).mat M' F.entRoles.zslot 0 0 = z := by
    rw [ent_zslot, F.aug_pos_entry ex hag mem_zeta Nat.zero_lt_one Nat.zero_lt_one]
    show M .zeta 0 0 = z
    rw [EM.zeta]
  rw [hz0, lay_P]
  refine ⟨hz.root, hz.prim, fun x y hx hy => ?_⟩
  rw [F.hslot_frame ex TM hag (by rw [lay_P]; exact hx) (by rw [lay_P]; exact hy)]
  exact hz.entry x y hx hy

end CertFrame

end SymPlGH.Decision.Even.Exist
