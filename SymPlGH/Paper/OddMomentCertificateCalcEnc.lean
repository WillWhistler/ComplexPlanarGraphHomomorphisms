module

public import SymPlGH.Paper.OddMomentCertificateCalcEncDef

/-!
# Encodings from a standard string

Section 43.2. The encoding `enc_{p;X}` of a string `X` from a standard string `p` (`Calc.encS`), the
wires of `X` appended one at a time; `enc_{i;X} = encS (i, []) X` and `enc_X = encS (none, []) X`. An
encoding is an isometry (`Calc.encS_iso`), the encoding of a juxtaposition is obtained part by part
(`Calc.encS_append`), and the encoding of exchangeable wires carries them to the front of the
exchangeable wires by exchanges (`Calc.encS_ex`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

namespace Calc

variable {K : Calc}

/-- Appending the last wire. -/
theorem encS_snoc (p : Std) (X : List Lt) (L : Lt) :
    K.encS p (X ++ [L]) = K.encStep (K.ssz p * K.sz X) (K.encS p X) L := by
  unfold encS
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have h1 : (X ++ [L]).take X.length = X := List.take_left' rfl
  have h2 : (X ++ [L]).getD X.length (Lt.ex false) = L := by simp
  rw [h1, h2]
  congr 1
  refine List.foldl_ext _ _ _ fun a k hk => ?_
  have hk' : k < X.length := List.mem_range.mp hk
  have h3 : (X ++ [L]).take k = X.take k := List.take_append_of_le_length hk'.le
  have h4 : (X ++ [L]).getD k (Lt.ex false) = X.getD k (Lt.ex false) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk']
  rw [h3, h4]

/-- **The encodings are isometries**, with typed and boxed parts. -/
theorem encS_iso (hW : K.WF) (hR : K.RemRel) (hX : K.ExRel) {p : Std} (hp : K.VStd p) (X : List Lt)
    (hX' : ∀ l, Lt.rem l ∈ X → l < K.nRem) :
    PIso K.ssz (K.ssz p * K.sz X) (K.encS p X) ∧
      ∀ e ∈ K.encS p X, K.VStd e.1 ∧ Boxed (K.ssz e.1) (K.ssz p * K.sz X) e.2 := by
  induction X using List.reverseRecOn with
  | nil =>
    rw [encS_nil, sz_nil, Nat.mul_one]
    refine ⟨?_, ?_⟩
    · simp only [PIso, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gram_fid]
    · intro e he
      simp only [List.mem_singleton] at he
      subst he; exact ⟨hp, boxed_fid _⟩
  | append_singleton X L ih =>
    obtain ⟨ih1, ih2⟩ := ih fun l h => hX' l (List.mem_append_left _ h)
    have hL : K.VLt L := by
      cases L with
      | ex b => trivial
      | rem l => exact hX' l (List.mem_append_right _ (List.mem_singleton_self _))
    rw [encS_snoc, sz_append, sz_single, ← Nat.mul_assoc]
    refine ⟨encStep_iso hX hR ih1 (fun e he => (ih2 e he).2) (fun e he => (ih2 e he).1) hL, ?_⟩
    intro f hf
    exact ⟨encStep_vstd hW (fun e he => (ih2 e he).1) hL f hf, encStep_boxed f hf⟩

theorem encS_boxed (p : Std) (X : List Lt) : ∀ e ∈ K.encS p X, Boxed (K.ssz e.1) (K.ssz p * K.sz X) e.2 := by
  induction X using List.reverseRecOn with
  | nil =>
    intro e he
    rw [encS_nil, List.mem_singleton] at he
    subst he
    rw [sz_nil, Nat.mul_one]; exact boxed_fid _
  | append_singleton X L _ =>
    intro e he
    rw [encS_snoc] at he
    rw [sz_append, sz_single, ← Nat.mul_assoc]
    exact encStep_boxed e he

/-- **The encoding of a juxtaposition**, part by part. -/
theorem encS_append (p : Std) (X Y : List Lt) :
    K.encS p (X ++ Y) = (K.encS p X).flatMap fun e => (K.encS e.1 Y).map fun f =>
      (f.1, fmul (K.ssz f.1) (K.ssz e.1 * K.sz Y) (K.ssz p * K.sz (X ++ Y)) f.2
        (fkron (K.ssz e.1) (K.ssz p * K.sz X) (K.sz Y) (K.sz Y) e.2 (fid (K.sz Y)))) := by
  induction Y using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    have : ∀ e ∈ K.encS p X, ((K.encS e.1 []).map fun f => (f.1, fmul (K.ssz f.1) (K.ssz e.1 * K.sz [])
        (K.ssz p * K.sz X) f.2 (fkron (K.ssz e.1) (K.ssz p * K.sz X) (K.sz []) (K.sz []) e.2 (fid (K.sz []))))) =
        [e] := by
      intro e he
      rw [encS_nil, List.map_cons, List.map_nil]
      dsimp only
      rw [sz_nil, Nat.mul_one, fkron_fid1_r', fmul_fid_lh rfl rfl, fbox_fbox, fbox_of_boxed (K.encS_boxed p X e he)]
    rw [List.flatMap_congr this, List.flatMap_singleton']
  | append_singleton Y L ih =>
    rw [← List.append_assoc, encS_snoc, ih]
    simp only [encStep, List.flatMap_assoc, List.flatMap_map, encS_snoc, List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun e _ => List.flatMap_congr fun f _ => List.map_congr_left fun g _ => ?_
    simp only [Function.comp, Prod.mk.injEq, true_and]
    simp only [sz_append, sz_single, Nat.mul_assoc]
    rw [fmul_kron_fid_h rfl rfl rfl, ← fkron_assoc_g (R := K.sz Y * K.ldim L) (C' := K.sz Y * K.ldim L) rfl rfl rfl
      (by ring), fkron_fid, fmul_assoc_h rfl rfl]
    simp only [Nat.mul_assoc]

/-- **The encoding of exchangeable wires** has one part, carrying them to the front of the exchangeable
wires by a generated map. -/
theorem encS_ex (p : Std) (B : List Bool) : ∃ ρ, K.GenX (p.2 ++ B) (B.reverse ++ p.2) ρ ∧
    K.encS p (ux B) = [((p.1, B.reverse ++ p.2),
      K.J (rl p.1) (rl p.1) (ux (p.2 ++ B)) (ux (B.reverse ++ p.2)) (K.I (rl p.1)) ρ)] := by
  obtain ⟨i, V⟩ := p
  induction B using List.reverseRecOn with
  | nil =>
    refine ⟨fid (K.xsz V), genX_cast (GenX.id V) (by simp) (by simp) rfl, ?_⟩
    simp only [ux_nil, encS_nil, List.reverse_nil, List.nil_append, List.append_nil, J, I, ssz, stdL, rl, xsz, ux,
      List.map_nil]
    rw [fkron_fid, sz_append]
  | append_singleton B b ih =>
    obtain ⟨ρ, hρ, he⟩ := ih
    refine ⟨fmul (K.xsz (b :: (B.reverse ++ V))) (K.xsz ((B.reverse ++ V) ++ [b])) (K.xsz ((V ++ B) ++ [b]))
      (K.cfront (Lt.ex b) (B.reverse ++ V))
      (fkron (K.xsz (B.reverse ++ V)) (K.xsz (V ++ B)) (K.xsz [b]) (K.xsz [b]) ρ (fid (K.xsz [b]))),
      genX_cast (GenX.comp (GenX.jux hρ (GenX.id [b])) (cfront_genX b (B.reverse ++ V))) (by simp) (by simp) rfl, ?_⟩
    rw [ux_append, show ux [b] = [Lt.ex b] from rfl, encS_snoc, he]
    simp only [encStep, app, cmpW, List.flatMap_cons, List.map_cons, List.flatMap_nil, List.map_nil, List.append_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    congr 2
    unfold J I one
    simp only [ssz, stdL, rl, ux, xsz, ldim, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      sz_append, sz_cons, sz_nil, sz_single, Nat.mul_assoc, Nat.mul_one]
    set r := K.sz (i.elim [] fun l => [Lt.rem l])
    set e := K.dX b
    set w := K.sz (List.map Lt.ex B.reverse)
    set v := K.sz (List.map Lt.ex V)
    set u := K.sz (List.map Lt.ex B)
    rw [fid_kron_eq (n := r * (e * (w * v))) (by ring), fmul_fid_lh rfl rfl, fbox_fkron_h rfl rfl,
      ← fkron_assoc_g (R := w * (v * e)) (C' := v * (u * e)) (by ring) (by ring) rfl rfl,
      fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fid_lh rfl rfl, fbox_fid' rfl rfl]

end Calc

end SymPlGH.Paper.OddMomentCertificate
