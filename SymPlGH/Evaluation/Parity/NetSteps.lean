module

public import SymPlGH.Evaluation.Parity.ClassNet

/-!
# Composite steps of class networks: a bowtie between the two rails

See Section 16. On a word `[A, P, R, B]` the step
inserts a centre `C` and two new rail marks `Po`, `Ro` between `P` and
`R`, with edges `C R`, `P C`, `Po C`, `P Po`, `Ro R`, `C Ro` of the given
multiplicities, and closes `C`, `R` and `P`. The result is the word
`[A, Po, Ro, B]`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)}

/-- **One bowtie between the rails, closing the old rail marks.** -/
theorem ClassNet.step_mid {A P R B Po Ro C : ℕ} (hnd : [A, P, R, B, Po, Ro, C].Nodup)
    {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L [A, P, R, B] d g)
    (e1 e2 e3 e4 e5 e6 : ℕ) (hPo : d Po = 0) (hRo : d Ro = 0) (hC : d C = 0)
    (hdC : L.period ∣ e1 + e2 + e3 + e6) (hdR : L.period ∣ d R + e1 + e5)
    (hdP : L.period ∣ d P + e2 + e4) :
    ClassNet ι L [A, Po, Ro, B]
      (fun nm => if nm = Po then e3 + e4 else if nm = Ro then e5 + e6 else d nm)
      (fun v => ∑ p, ∑ r, ∑ c, g (Function.update (Function.update v P p) R r) *
        (L.core c r ^ e1 * L.core p c ^ e2 * L.core (v Po) c ^ e3 * L.core p (v Po) ^ e4 *
          L.core (v Ro) r ^ e5 * L.core c (v Ro) ^ e6)) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hAP, hAR, hAB, hAPo, hARo, hAC⟩, ⟨hPR, hPB, hPPo, hPRo, hPC⟩, ⟨hRB, hRPo, hRRo, hRC⟩,
    ⟨hBPo, hBRo, hBC⟩, ⟨hPoRo, hPoC⟩, hRoC⟩ := hnd
  have hPA : ¬P = A := Ne.symm hAP
  have hRA : ¬R = A := Ne.symm hAR
  have hBA : ¬B = A := Ne.symm hAB
  have hPoA : ¬Po = A := Ne.symm hAPo
  have hRoA : ¬Ro = A := Ne.symm hARo
  have hCA : ¬C = A := Ne.symm hAC
  have hRP : ¬R = P := Ne.symm hPR
  have hBP : ¬B = P := Ne.symm hPB
  have hPoP : ¬Po = P := Ne.symm hPPo
  have hRoP : ¬Ro = P := Ne.symm hPRo
  have hCP : ¬C = P := Ne.symm hPC
  have hBR : ¬B = R := Ne.symm hRB
  have hPoR : ¬Po = R := Ne.symm hRPo
  have hRoR : ¬Ro = R := Ne.symm hRRo
  have hCR : ¬C = R := Ne.symm hRC
  have hPoB : ¬Po = B := Ne.symm hBPo
  have hRoB : ¬Ro = B := Ne.symm hBRo
  have hCB : ¬C = B := Ne.symm hBC
  have hRoPo : ¬Ro = Po := Ne.symm hPoRo
  have hCPo : ¬C = Po := Ne.symm hPoC
  have hCRo : ¬C = Ro := Ne.symm hRoC
  have s1 : ClassNet ι L [P, R, B, A] d g := h.rotate
  have s2 : ClassNet ι L [R, B, A, P] d g := s1.rotate
  have s3 := s2.prepend (u := C) (by simp [hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]) hC
  have s4 := s3.edge e1
  have s5 : ClassNet ι L [P, C, R, B, A] _ _ := s4.rotate.rotate.rotate.rotate
  have s6 := s5.edge e2
  have s7 : ClassNet ι L [C, R, B, A, P] _ _ := s6.rotate
  have s8 := s7.prepend (u := Po) (by simp [hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]) (by simp [addDeg, hPo, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s9 := s8.edge e3
  have s10 : ClassNet ι L [P, Po, C, R, B, A] _ _ := s9.rotate.rotate.rotate.rotate.rotate
  have s11 := s10.edge e4
  have s12 : ClassNet ι L [R, B, A, P, Po, C] _ _ := s11.rotate.rotate.rotate
  have s13 := s12.prepend (u := Ro) (by simp [hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]) (by simp [addDeg, hRo, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s14 := s13.edge e5
  have s15 : ClassNet ι L [C, Ro, R, B, A, P, Po] _ _ :=
    s14.rotate.rotate.rotate.rotate.rotate.rotate
  have s16 := s15.edge e6
  have s17 := s16.hide (by
    convert hdC using 1
    simp [addDeg, hC, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s18 : ClassNet ι L [R, B, A, P, Po, Ro] _ _ := s17.rotate
  have s19 := s18.hide (by
    convert hdR using 1
    simp [addDeg, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s20 : ClassNet ι L [P, Po, Ro, B, A] _ _ := s19.rotate.rotate
  have s21 := s20.hide (by
    convert hdP using 1
    simp [addDeg, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s22 : ClassNet ι L [A, Po, Ro, B] _ _ := s21.rotate.rotate.rotate
  refine (s22.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hg : g (Function.update (Function.update (Function.update v P p) R r) C c) =
        g (Function.update (Function.update v P p) R r) :=
      h.local' _ _ fun nm hnm => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl | rfl <;> simp [Function.update_apply, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]
    simp only [Function.update_apply, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo, ite_true, ite_false, hg]
    ring
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl <;> simp [addDeg, hPo, hRo, hAP, hAR, hAB, hAPo, hARo, hAC, hPR, hPB, hPPo, hPRo, hPC, hRB, hRPo, hRRo, hRC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hPA, hRA, hBA, hPoA, hRoA, hCA, hRP, hBP, hPoP, hRoP, hCP, hBR, hPoR, hRoR, hCR, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]

/-- **The first bowtie**, on the word `[A, B]` with rail marks `A`, `B`. -/
theorem ClassNet.stepFirst {A B Po Ro C : ℕ} (hnd : [A, B, Po, Ro, C].Nodup)
    {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L [A, B] d g)
    (e1 e2 e3 e4 e5 e6 : ℕ) (hPo : d Po = 0) (hRo : d Ro = 0) (hC : d C = 0)
    (hdC : L.period ∣ e1 + e2 + e3 + e6) :
    ClassNet ι L [A, Po, Ro, B]
      (fun nm => if nm = Po then e3 + e4 else if nm = Ro then e5 + e6
        else if nm = A then d A + e2 + e4 else if nm = B then d B + e1 + e5 else d nm)
      (fun v => ∑ c, g v *
        (L.core c (v B) ^ e1 * L.core (v A) c ^ e2 * L.core (v Po) c ^ e3 *
          L.core (v A) (v Po) ^ e4 * L.core (v Ro) (v B) ^ e5 * L.core c (v Ro) ^ e6)) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hAB, hAPo, hARo, hAC⟩, ⟨hBPo, hBRo, hBC⟩, ⟨hPoRo, hPoC⟩, hRoC⟩ := hnd
  have hBA : ¬B = A := Ne.symm hAB
  have hPoA : ¬Po = A := Ne.symm hAPo
  have hRoA : ¬Ro = A := Ne.symm hARo
  have hCA : ¬C = A := Ne.symm hAC
  have hPoB : ¬Po = B := Ne.symm hBPo
  have hRoB : ¬Ro = B := Ne.symm hBRo
  have hCB : ¬C = B := Ne.symm hBC
  have hRoPo : ¬Ro = Po := Ne.symm hPoRo
  have hCPo : ¬C = Po := Ne.symm hPoC
  have hCRo : ¬C = Ro := Ne.symm hRoC
  have s1 : ClassNet ι L [B, A] d g := h.rotate
  have s3 := s1.prepend (u := C) (by simp [hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]) hC
  have s4 := s3.edge e1
  have s5 : ClassNet ι L [A, C, B] _ _ := s4.rotate.rotate
  have s6 := s5.edge e2
  have s7 : ClassNet ι L [C, B, A] _ _ := s6.rotate
  have s8 := s7.prepend (u := Po) (by simp [hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]) (by simp [addDeg, hPo, hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s9 := s8.edge e3
  have s10 : ClassNet ι L [A, Po, C, B] _ _ := s9.rotate.rotate.rotate
  have s11 := s10.edge e4
  have s12 : ClassNet ι L [B, A, Po, C] _ _ := s11.rotate.rotate.rotate
  have s13 := s12.prepend (u := Ro) (by simp [hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]) (by simp [addDeg, hRo, hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s14 := s13.edge e5
  have s15 : ClassNet ι L [C, Ro, B, A, Po] _ _ := s14.rotate.rotate.rotate.rotate
  have s16 := s15.edge e6
  have s17 := s16.hide (by
    convert hdC using 1
    simp [addDeg, hC, hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo])
  have s22 : ClassNet ι L [A, Po, Ro, B] _ _ := s17.rotate.rotate
  refine (s22.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hg : g (Function.update v C c) = g v :=
      h.local' _ _ fun nm hnm => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> simp [Function.update_apply, hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]
    simp only [Function.update_apply, hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo, ite_true, ite_false, hg]
    ring
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl <;> simp [addDeg, hPo, hRo, hAB, hAPo, hARo, hAC, hBPo, hBRo, hBC, hPoRo, hPoC, hRoC, hBA, hPoA, hRoA, hCA, hPoB, hRoB, hCB, hRoPo, hCPo, hCRo]

/-- **The last bowtie**, closing the rails onto the marks `A`, `B`. -/
theorem ClassNet.stepLast {A P R B C : ℕ} (hnd : [A, P, R, B, C].Nodup)
    {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L [A, P, R, B] d g)
    (e1 e2 e3 e4 e5 e6 : ℕ) (hC : d C = 0)
    (hdC : L.period ∣ e1 + e2 + e3 + e6) (hdR : L.period ∣ d R + e1 + e5)
    (hdP : L.period ∣ d P + e2 + e4) :
    ClassNet ι L [A, B]
      (fun nm => if nm = A then d A + e3 + e4 else if nm = B then d B + e5 + e6 else d nm)
      (fun v => ∑ c, ∑ r, ∑ p, g (Function.update (Function.update v P p) R r) *
        (L.core c r ^ e1 * L.core p c ^ e2 * L.core (v A) c ^ e3 * L.core (v A) p ^ e4 *
          L.core r (v B) ^ e5 * L.core c (v B) ^ e6)) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hAP, hAR, hAB, hAC⟩, ⟨hPR, hPB, hPC⟩, ⟨hRB, hRC⟩, hBC⟩ := hnd
  have hPA : ¬P = A := Ne.symm hAP
  have hRA : ¬R = A := Ne.symm hAR
  have hBA : ¬B = A := Ne.symm hAB
  have hCA : ¬C = A := Ne.symm hAC
  have hRP : ¬R = P := Ne.symm hPR
  have hBP : ¬B = P := Ne.symm hPB
  have hCP : ¬C = P := Ne.symm hPC
  have hBR : ¬B = R := Ne.symm hRB
  have hCR : ¬C = R := Ne.symm hRC
  have hCB : ¬C = B := Ne.symm hBC
  have s1 : ClassNet ι L [P, R, B, A] d g := h.rotate
  have s2 : ClassNet ι L [R, B, A, P] d g := s1.rotate
  have s3 := s2.prepend (u := C) (by simp [hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB]) hC
  have s4 := s3.edge e1
  have s5 : ClassNet ι L [P, C, R, B, A] _ _ := s4.rotate.rotate.rotate.rotate
  have s6 := s5.edge e2
  have s7 : ClassNet ι L [A, P, C, R, B] _ _ := s6.rotate.rotate.rotate.rotate
  have s8 := s7.edge e4
  have s9 : ClassNet ι L [P, C, R, B, A] _ _ := s8.rotate
  have s10 := s9.hide (by
    convert hdP using 1
    simp [addDeg, hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB])
  have s11 : ClassNet ι L [A, C, R, B] _ _ := s10.rotate.rotate.rotate
  have s12 := s11.edge e3
  have s13 : ClassNet ι L [R, B, A, C] _ _ := s12.rotate.rotate
  have s14 := s13.edge e5
  have s15 := s14.hide (by
    convert hdR using 1
    simp [addDeg, hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB])
  have s16 : ClassNet ι L [C, B, A] _ _ := s15.rotate.rotate
  have s17 := s16.edge e6
  have s18 := s17.hide (by
    convert hdC using 1
    simp [addDeg, hC, hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB])
  have s19 : ClassNet ι L [A, B] _ _ := s18.rotate
  refine (s19.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun p _ => ?_
    have hg : g (Function.update (Function.update (Function.update v C c) R r) P p) =
        g (Function.update (Function.update v P p) R r) :=
      h.local' _ _ fun nm hnm => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl | rfl <;> simp [Function.update_apply, hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB]
    simp only [Function.update_apply, hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB, ite_true, ite_false, hg]
    ring
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl <;> simp [addDeg, add_right_comm, hAP, hAR, hAB, hAC, hPR, hPB, hPC, hRB, hRC, hBC, hPA, hRA, hBA, hCA, hRP, hBP, hCP, hBR, hCR, hCB]

end SymPlGH.Evaluation.Parity
