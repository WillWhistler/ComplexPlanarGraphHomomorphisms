module

public import SymPlGH.Hardness.Ordinary.CableAtomsBasic
public import SymPlGH.Problem.GadgetSeam

@[expose] public section

attribute [local simp] Function.swap

/-!
# The variable of degree three on a cable

Theorem 27.1 (the palette carries `eq3` on the left)
and Lemma 37.2.

The drawing (`eq3Gadget`) has the ports `b₀ o₀ b₁ o₁ b₂ o₂`. A base vertex `β`
is joined to `b₀` by the code `E`, and a tag vertex `ω` to `o₁` by `O`; two
crossings of Lemma 32.4 (`identityGadget`, ports `o, b, o', b'`) join `β` to `b₁`
across the wire `ω – o₀`, and `β` to `b₂` across the wire `ω – o₂`. The first
crossing with the two edges is `eq3Left` (ports `b₀ o₀ b₁ o₁ ω β`); the second
crossing is joined to it along `ω, β` (`Gadget.seam`). Every vertex has tally
zero. The value is `[b₀ ~E b₁ ~E b₂][o₀ ~O o₁ ~O o₂]` up to the constant,
which is `w^{-3} [x₀ = x₁ = x₂]` on the pairs of the cable (`liftedEq3`).
-/

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.Drawn SymPlGH.Cable
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- The number of colours of one outer label. -/
def outerSize : ℕ := C.s * 2 ^ C.e * C.h

/-- The labels of `eq3`. -/
structure Eq3Index (C : SeparatedChart P L X) (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    extends BasicIndex C R where
  iE3 : Fin m
  readE3 : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iE3 u v) =
    if SameE C u v then (((fibreSize C : ℂ) ^ 3 * (C.h * outerSize C)))⁻¹ else 0

/-- The first crossing of `eq3` with its two edges: ports `b₀ o₀ b₁ o₁ ω β`. -/
def eq3Left (Lb : ChartLabels L R) (ei : Eq3Index C R) : Gadget Lb.nb 6 :=
  rot (rot (rot (adj (bare (rot (adj (rot (bare (identityGadget C Lb ei.toBasicIndex))) ⟨0, by omega⟩
    (Lb.lab ei.iE3)))) ⟨0, by omega⟩ (Lb.lab ei.iO))))

/-- The value of the left ternary-equality gadget is the `iE3` label entry at ports `5, 0` times
    the `iO` label entry at ports `3, 4` times the identity gadget value at ports `1, 2, 4, 5`. -/
theorem eq3Left_value (Lb : ChartLabels L R) (ei : Eq3Index C R) (x : Fin 6 → Fin L.order) :
    (eq3Left C Lb ei).value Lb.M x = Lb.M (Lb.lab ei.iE3) (x 5) (x 0) * Lb.M (Lb.lab ei.iO) (x 3) (x 4) *
      (identityGadget C Lb ei.toBasicIndex).value Lb.M ![x 1, x 2, x 4, x 5] := by
  unfold eq3Left
  simp only [rot_value, adj_value, bare_value]
  have e1 : ∀ i : Fin 4, (((((((x ∘ ⇑(finRotate (4 + 2))) ∘ ⇑(finRotate (4 + 2))) ∘ ⇑(finRotate (4 + 2))) ∘
      Fin.succ) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ Fin.succ) i = ![x 1, x 2, x 4, x 5] i := by
    intro i; fin_cases i <;> rfl
  rw [funext e1]
  show (crossGadget Lb ![Lb.lab ei.iEs, Lb.lab ei.iO, Lb.lab ei.iE, Lb.lab ei.iO]).value Lb.M
      (![x 1, x 2, x 4, x 5] ∘ ⇑(finRotate (2 + 2))) * Lb.M (Lb.lab ei.iE3) (x 5) (x 0) *
        Lb.M (Lb.lab ei.iO) (x 3) (x 4) = _
  ring

/-- **The reading of the identity gadget** at any pins `(o, b, o', b')`. -/
theorem identityGadget_read (Lb : ChartLabels L R) (bi : BasicIndex C R) (p : Fin 4 → Fin L.order) :
    Lb.F.complexEmbedding ((identityGadget C Lb bi).value Lb.M p) = eCode C (p 1) (p 3) * oCode C (p 0) (p 2) := by
  rw [rot_value]
  rw [crossGadget_read C Lb bi.iEs bi.iO bi.iE (fun u v => (crossConst C * C.h)⁻¹ * eCode C u v)
    (fun u v => 1 * eCode C u v) (fun u v => by rw [bi.readEs]; simp [eCode])
    (fun u v => by rw [bi.readE]; simp [eCode]) bi.readO]
  rw [crossForm_eq C _ _ (eCode_blind C _) (eCode_blind C _)]
  have hN : crossConst C * C.h ≠ 0 := by
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    unfold crossConst
    exact mul_ne_zero (mul_ne_zero this (mul_ne_zero (mul_ne_zero (h_ne_zero C) hs)
      (pow_ne_zero _ two_ne_zero))) (h_ne_zero C)
  have f0 : (p ∘ finRotate 4) 0 = p 1 := rfl
  have f1 : (p ∘ finRotate 4) 1 = p 2 := rfl
  have f2 : (p ∘ finRotate 4) 2 = p 3 := rfl
  have f3 : (p ∘ finRotate 4) 3 = p 0 := rfl
  simp only [f0, f1, f2, f3, one_mul, mul_assoc, ← Finset.mul_sum]
  rw [sum_eCode]
  have hO : oCode C (p 2) (p 0) = oCode C (p 0) (p 2) := by unfold oCode; simp only [eq_comm]
  rw [hO]
  field_simp
  rw [div_eq_iff hN]
  ring

/-- A sum over `Fin 2 → α` is a double sum over the entries. -/
theorem sum_fin2 {α : Type} [Fintype α] (f : (Fin 2 → α) → ℂ) : ∑ z, f z = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Summing against `E` over a class: `h` times the value at the base. -/
theorem sum_eCode_mul (u : Fin L.order) (F : Fin L.order → ℂ) (hF : ∀ i p y a a',
    F (colour C i p y a) = F (colour C i p y a')) :
    ∑ β, eCode C u β * F β = C.h * F u := by
  obtain ⟨⟨i₀, p₀, y₀, a₀⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  have hu : C.label.symm (i₀, p₀, y₀, a₀) = colour C i₀ p₀ y₀ a₀ := rfl
  rw [hu, sum_label C]
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single p₀, Finset.sum_eq_single y₀]
  · simp only [eCode, SameE, SameF, label_colour, and_self, ite_true, one_mul]
    rw [Finset.sum_congr rfl fun a _ => hF i₀ p₀ y₀ a a₀]
    simp
  · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [eCode, SameE, SameF, label_colour, Ne.symm hy]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [eCode, SameE, SameF, label_colour, Ne.symm hp]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [eCode, SameE, SameF, label_colour, Ne.symm hi]
  · simp

/-- Summing against `O` over an outer class: `s 2^e h` times the value at the label. -/
theorem sum_oCode_mul (u : Fin L.order) (G : Fin L.order → ℂ) (hG : ∀ v v', (C.label v).1 = (C.label v').1 → G v = G v') :
    ∑ ω, oCode C u ω * G ω = outerSize C * G u := by
  rw [sum_label C]
  rw [Finset.sum_eq_single (C.label u).1]
  · simp only [oCode, label_colour, ite_true, one_mul]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
      hG (colour C (C.label u).1 r y a) u (by simp [label_colour])]
    simp [outerSize]
    ring
  · intro i _ hi
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [oCode, label_colour, Ne.symm hi]
  · simp

/-- The E-code does not depend on the hidden coordinate of its second colour. -/
theorem eCode_left_blind (v : Fin L.order) : ∀ i p y a a',
    eCode C v (colour C i p y a) = eCode C v (colour C i p y a') := by
  intro i p y a a'; simp [eCode, SameE, SameF, label_colour]

/-- The E-code binary is symmetric. -/
theorem eCode_symm (u v : Fin L.order) : eCode C u v = eCode C v u := by
  unfold eCode SameE SameF; simp only [eq_comm]

/-- The O-code binary is symmetric. -/
theorem oCode_symm (u v : Fin L.order) : oCode C u v = oCode C v u := by
  unfold oCode; simp only [eq_comm]

/-- The indicator of the same E-class, scaled by `c`, is `c` times the E-code. -/
theorem ite_sameE (c : ℂ) (u v : Fin L.order) : (if SameE C u v then c else 0) = c * eCode C v u := by
  rw [eCode_symm]; unfold eCode; split_ifs <;> simp

/-- The indicator of the same O-class is the O-code. -/
theorem ite_sameO (u v : Fin L.order) : (if SameO C u v then (1 : ℂ) else 0) = oCode C u v := rfl

/-- **The drawing of `eq3`.** -/
def eq3Gadget (Lb : ChartLabels L R) (ei : Eq3Index C R) : Gadget Lb.nb 6 :=
  Gadget.seam (a := 4) (k := 2) (c := 2) (eq3Left C Lb ei) (identityGadget C Lb ei.toBasicIndex)

/-- Under the complex embedding, the ternary-equality gadget has value `fibreSize⁻³` times the
    E-codes of ports `0, 2` and `0, 4` times the O-codes of ports `1, 3` and `3, 5`. -/
theorem eq3Gadget_read (Lb : ChartLabels L R) (ei : Eq3Index C R) (x : Fin 6 → Fin L.order) :
    Lb.F.complexEmbedding ((eq3Gadget C Lb ei).value Lb.M x) =
      ((fibreSize C : ℂ) ^ 3)⁻¹ * (eCode C (x 0) (x 2) * eCode C (x 0) (x 4)) *
        (oCode C (x 1) (x 3) * oCode C (x 3) (x 5)) := by
  unfold eq3Gadget
  rw [seam_value, map_sum, sum_fin2]
  simp only [eq3Left_value, map_mul, identityGadget_read, Lb.labRead, ei.readE3, ei.readO]
  have a0 : ∀ u v : Fin L.order, Fin.append (fun i : Fin 4 => x (Fin.castAdd 2 i)) ![u, v] 0 = x 0 := fun _ _ => rfl
  have a1 : ∀ u v : Fin L.order, Fin.append (fun i : Fin 4 => x (Fin.castAdd 2 i)) ![u, v] 1 = x 1 := fun _ _ => rfl
  have a2 : ∀ u v : Fin L.order, Fin.append (fun i : Fin 4 => x (Fin.castAdd 2 i)) ![u, v] 2 = x 2 := fun _ _ => rfl
  have a3 : ∀ u v : Fin L.order, Fin.append (fun i : Fin 4 => x (Fin.castAdd 2 i)) ![u, v] 3 = x 3 := fun _ _ => rfl
  have a4 : ∀ u v : Fin L.order, Fin.append (fun i : Fin 4 => x (Fin.castAdd 2 i)) ![u, v] 4 = u := fun _ _ => rfl
  have a5 : ∀ u v : Fin L.order, Fin.append (fun i : Fin 4 => x (Fin.castAdd 2 i)) ![u, v] 5 = v := fun _ _ => rfl
  have b0 : ∀ u v : Fin L.order, Fin.append (fun j : Fin 2 => x (Fin.natAdd 4 j.rev)) ![u, v] 0 = x 5 := fun _ _ => rfl
  have b1 : ∀ u v : Fin L.order, Fin.append (fun j : Fin 2 => x (Fin.natAdd 4 j.rev)) ![u, v] 1 = x 4 := fun _ _ => rfl
  have b2 : ∀ u v : Fin L.order, Fin.append (fun j : Fin 2 => x (Fin.natAdd 4 j.rev)) ![u, v] 2 = u := fun _ _ => rfl
  have b3 : ∀ u v : Fin L.order, Fin.append (fun j : Fin 2 => x (Fin.natAdd 4 j.rev)) ![u, v] 3 = v := fun _ _ => rfl
  simp only [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ite_sameE, ite_sameO]
  set c : ℂ := ((fibreSize C : ℂ) ^ 3 * (C.h * outerSize C))⁻¹
  have step : ∀ ω β : Fin L.order,
      c * eCode C (x 0) β * oCode C (x 3) ω * (eCode C (x 2) β * oCode C (x 1) ω) *
        (eCode C (x 4) β * oCode C (x 5) ω) =
      c * (oCode C (x 3) ω * (oCode C (x 1) ω * oCode C (x 5) ω)) *
        (eCode C (x 0) β * (eCode C (x 2) β * eCode C (x 4) β)) := fun _ _ => by ring
  simp only [step, ← Finset.mul_sum]
  rw [sum_eCode_mul C (x 0) _ (fun i p y a a' => by rw [eCode_left_blind C (x 2) i p y a a',
    eCode_left_blind C (x 4) i p y a a'])]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_oCode_mul C (x 3) _ (fun v v' h => by unfold oCode; rw [h])]
  rw [eCode_symm C (x 2) (x 0), eCode_symm C (x 4) (x 0), oCode_symm C (x 1) (x 3), oCode_symm C (x 5) (x 3)]
  have hh := h_ne_zero C
  have ho : (outerSize C : ℂ) ≠ 0 := by
    have := C.s_pos; have := C.two_le_h
    exact_mod_cast (show outerSize C ≠ 0 from
      Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by positivity)) (by omega))
  simp only [c]
  field_simp

/-- The ternary-equality gadget is linked. -/
theorem eq3Gadget_linked (Lb : ChartLabels L R) (ei : Eq3Index C R) : Linked (eq3Gadget C Lb ei) := by
  have hI : Linked (identityGadget C Lb ei.toBasicIndex) := rot_linked _ (crossGadget_linked Lb _)
  have hL : Linked (eq3Left C Lb ei) := by
    unfold eq3Left
    exact rot_linked _ (rot_linked _ (rot_linked _ (bare_adj_linked _ _
      (rot_linked _ (rot_bare_adj_linked _ _ hI)))))
  exact linked_of_connected _ (seam_connected (a := 4) (k := 1) (c := 2) _ _
    (connected_of_linked _ hL) (connected_of_linked _ hI))

/-- The ternary-equality gadget has zero tally. -/
theorem eq3Gadget_tallied (Lb : ChartLabels L R) (ei : Eq3Index C R) :
    Tallied (eq3Gadget C Lb ei) Lb.charge fun _ => 0 := by
  have hI : Tallied (identityGadget C Lb ei.toBasicIndex) Lb.charge fun _ => 0 :=
    rot_tallied_zero _ _ (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge]))
  have hL : Tallied (eq3Left C Lb ei) Lb.charge fun _ => 0 := by
    unfold eq3Left
    refine rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ (adj_tallied_zero _ _ _ _
      (Lb.labCharge _) (bare_tallied_zero _ _ (rot_tallied_zero _ _ (adj_tallied_zero _ _ _ _
      (Lb.labCharge _) (rot_tallied_zero _ _ (bare_tallied_zero _ _ hI))))))))
  exact seam_tallied _ _ _ hL hI

/-- The strand pins of three cable colours list the two wires of each colour in order. -/
theorem pins_three (x : Fin 3 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    strandPins (cableColour L) false x = ![cableColour L (x 0) 0, cableColour L (x 0) 1, cableColour L (x 1) 0,
      cableColour L (x 1) 1, cableColour L (x 2) 0, cableColour L (x 2) 1] := by
  funext t; fin_cases t <;> rfl

/-- If a function on `Fin 3` is not constant, its value at `0` differs from that at `1` or at `2`. -/
theorem fin3_ne {α : Type} {f : Fin 3 → α} (h : ∃ p p', f p ≠ f p') : f 0 ≠ f 1 ∨ f 0 ≠ f 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, p', hp⟩ := h
  apply hp
  have h1 := hc.1; have h2 := hc.2
  fin_cases p <;> fin_cases p' <;> simp_all

/-- Two colours with nonzero E-code have the same base block. -/
theorem eCode_ne_zero {u v : Fin L.order} (h : eCode C u v ≠ 0) : baseBlock C u = baseBlock C v := by
  unfold eCode at h
  split_ifs at h with hs
  · exact Prod.ext hs.1.1 hs.1.2
  · exact absurd rfl h

/-- Two colours with nonzero O-code have the same tag block. -/
theorem oCode_ne_zero {u v : Fin L.order} (h : oCode C u v ≠ 0) : tagBlock C u = tagBlock C v := by
  unfold oCode at h
  split_ifs at h with hs
  · exact hs
  · exact absurd rfl h

/-- Under the complex embedding, the ternary-equality table at three cable colours is `fibreSize⁻³`
    times the E-codes of the E-wire of the first colour with those of the second and third, times
    the O-codes of the O-wires of the first and second and of the second and third colours. -/
theorem eq3_table_read (Lb : ChartLabels L R) (ei : Eq3Index C R)
    (x : Fin 3 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    Lb.F.complexEmbedding ((eq3Gadget C Lb ei).value Lb.M (strandPins (cableColour L) false x)) =
      ((fibreSize C : ℂ) ^ 3)⁻¹ * (eCode C (cableColour L (x 0) 0) (cableColour L (x 1) 0) *
        eCode C (cableColour L (x 0) 0) (cableColour L (x 2) 0)) *
        (oCode C (cableColour L (x 0) 1) (cableColour L (x 1) 1) *
          oCode C (cableColour L (x 1) 1) (cableColour L (x 2) 1)) := by
  rw [pins_three, eq3Gadget_read]
  rfl

/-- **`eq3` on a cable.** -/
def liftedEq3 (Lb : ChartLabels L R) (ei : Eq3Index C R) (b : Cable C) :
    LiftedAtom (cableSetting C Lb ei.toCodeIndex b) 3 SymPlGH.Hardness.Sorted.Cycles.eq3 where
  table := gadgetTable C Lb ei.toCodeIndex b false (n := 3) (eq3Gadget C Lb ei)
  draw := gadgetDrawing C Lb ei.toCodeIndex b false (n := 3) (eq3Gadget C Lb ei)
  conn := gadgetDrawing_conn C Lb ei.toCodeIndex b false (n := 3) _
    (drawingConn_of_linked _ (eq3Gadget_linked C Lb ei))
  bal := gadgetDrawing_balanced C Lb ei.toCodeIndex b false (n := 3) _ (eq3Gadget_tallied C Lb ei)
  local₀ x hx := by
    refine eq_zero_of_embedding ((eq3_table_read C Lb ei x).trans ?_)
    by_contra hne
    have h1 : eCode C (cableColour L (x 0) 0) (cableColour L (x 1) 0) ≠ 0 := fun h => hne (by rw [h]; ring)
    have h2 : eCode C (cableColour L (x 0) 0) (cableColour L (x 2) 0) ≠ 0 := fun h => hne (by rw [h]; ring)
    rcases fin3_ne hx with h | h
    · exact h (eCode_ne_zero C h1)
    · exact h (eCode_ne_zero C h2)
  local₁ x hx := by
    refine eq_zero_of_embedding ((eq3_table_read C Lb ei x).trans ?_)
    by_contra hne
    have h1 : oCode C (cableColour L (x 0) 1) (cableColour L (x 1) 1) ≠ 0 := fun h => hne (by rw [h]; ring)
    have h2 : oCode C (cableColour L (x 1) 1) (cableColour L (x 2) 1) ≠ 0 := fun h => hne (by rw [h]; ring)
    rcases fin3_ne hx with h | h
    · exact h (oCode_ne_zero C h1)
    · exact h ((oCode_ne_zero C h1).trans (oCode_ne_zero C h2))
  restrict y := by
    refine (eq3_table_read C Lb ei _).trans ?_
    rw [colour_emb', colour_emb', colour_emb', eCode_blockPair, eCode_blockPair, oCode_blockPair,
      oCode_blockPair, mul_one]
    simp only [SymPlGH.Hardness.Sorted.Cycles.eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero,
      List.getD_cons_succ, κ_eq]
    rw [show ((cableSetting C Lb ei.toCodeIndex b).w : ℂ) = fibreSize C from rfl, inv_pow]
    by_cases h1 : ((Fintype.equivFin (BlockPair C)).symm (y 0)).1 = ((Fintype.equivFin (BlockPair C)).symm (y 1)).1 <;>
    by_cases h2 : ((Fintype.equivFin (BlockPair C)).symm (y 0)).1 = ((Fintype.equivFin (BlockPair C)).symm (y 2)).1 <;>
    simp_all

end SymPlGH.Hardness.Ordinary.Moments
