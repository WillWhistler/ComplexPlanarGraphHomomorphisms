module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportMatePassage
public import SymPlGH.Evaluation.Odd.Record.PassageTwo

/-!
# The passages of a support letter algebra from the neutral passages of the wire

Lemma 15.17 (the passage of `X` passes every actual bimodule projection),
Lemma 15.16 (the half-passages of the bundles through `V` and `V^v`).

The letter algebra `H = [V, V^v]` of the wire has neutral passages `ρ_V : H V → V H` and `ρ_D : H V^v → V^v H`
(`NeutralWirePassages`): unitary from the neutral range `P H ⊗ X` onto `X ⊗ P H` (`P` a self-adjoint idempotent
bimodule projection), passing the cups of `V^v` and `V` on the neutral range, and natural there for the product of
the neutral range. The restrictions `p = ρ (Q ⊗ 1)` to the range of a projection `Q ≤ P` passed by `ρ` are partial
isometries onto the range of `Q` (`pV_iso`, `pV_coiso`, ...) and pass the cups (`support_cup_dual`,
`support_cup_wire`); the caps pass by the cabled passage when the bends are pivotal (`cap_of_cup_cable`).

At the neutral range itself (`Q = P`, passed by `ρ` since `ρ (P ⊗ 1) = ρ ρ^† ρ = (1 ⊗ P) ρ`), the restricted
passages are the support passages of `P` (`NeutralWirePassages.support`), unitary on its range
(`NeutralWirePassages.support_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

/-- **The neutral passages of the letter algebra of the wire** (Section 15): passages of
`[V, V^v]` past `V` and `V^v`, unitary from the range of a self-adjoint idempotent bimodule projection `P` (the neutral
range) onto it, passing the cups of `V^v` and `V` on that range, and natural there for the product of the range. -/
structure NeutralWirePassages where
  /-- The passage past `V`. -/
  ρV : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire]) ([wire] ++ [wire, wireDual])
  /-- The passage past `V^v`. -/
  ρD : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])
  /-- The neutral projection. -/
  P : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]
  bimod_wire : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) ρV
  bimod_dual : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) ρD
  P_bimod : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) P
  P_idem : ocomp (adjoinWire_laws laws hW) P P = P
  P_adj : oadj (adjoinWire_laws laws hW) P = P
  iso_wire : ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) ρV) ρV =
    otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wire])
  coiso_wire : ocomp (adjoinWire_laws laws hW) ρV (oadj (adjoinWire_laws laws hW) ρV) =
    otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) P
  iso_dual : ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) ρD) ρD =
    otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wireDual])
  coiso_dual : ocomp (adjoinWire_laws laws hW) ρD (oadj (adjoinWire_laws laws hW) ρD) =
    otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) P
  /-- The cup of `V^v` passes, on the neutral range. -/
  cup_dual :
    ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) ρV :
          (R.adjoinWire W).OMap ([wireDual] ++ ([wire, wireDual] ++ [wire]))
            ([wireDual] ++ ([wire] ++ [wire, wireDual])))
      (ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) ρD (oid (adjoinWire_laws laws hW) [wire]) :
          (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire])
            (([wireDual] ++ [wire, wireDual]) ++ [wire]))
        (otensor (adjoinWire_laws laws hW) P (ocup (adjoinWire_laws laws hW) wireDual) :
          (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wireDual, wire]))) =
      (otensor (adjoinWire_laws laws hW) (ocup (adjoinWire_laws laws hW) wireDual) P :
        (R.adjoinWire W).OMap [wire, wireDual] ([wireDual, wire] ++ [wire, wireDual]))
  /-- The cup of `V` passes, on the neutral range. -/
  cup_wire :
    ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) ρD :
          (R.adjoinWire W).OMap ([wire] ++ ([wire, wireDual] ++ [wireDual]))
            ([wire] ++ ([wireDual] ++ [wire, wireDual])))
      (ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) ρV (oid (adjoinWire_laws laws hW) [wireDual]) :
          (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wireDual])
            (([wire] ++ [wire, wireDual]) ++ [wireDual]))
        (otensor (adjoinWire_laws laws hW) P (ocup (adjoinWire_laws laws hW) wire) :
          (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wire, wireDual]))) =
      (otensor (adjoinWire_laws laws hW) (ocup (adjoinWire_laws laws hW) wire) P :
        (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wire, wireDual]))
  /-- The passage past `V^v`, on the neutral range, is natural for the product of the neutral range. -/
  mul_dual :
    ocomp (adjoinWire_laws laws hW)
        (ocomp (adjoinWire_laws laws hW) ρD
          (otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wireDual])))
        (otensor (adjoinWire_laws laws hW)
          (ocomp (adjoinWire_laws laws hW) (supportMul (laws := laws) hW) (otensor (adjoinWire_laws laws hW) P P))
          (oid (adjoinWire_laws laws hW) [wireDual])) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) (supportMul (laws := laws) hW))
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW)
            (ocomp (adjoinWire_laws laws hW) ρD
              (otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wireDual])))
            (oid (adjoinWire_laws laws hW) [wire, wireDual]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire, wireDual])
              (([wireDual] ++ [wire, wireDual]) ++ [wire, wireDual]))
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual])
            (ocomp (adjoinWire_laws laws hW) ρD
              (otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wireDual]))) :
            (R.adjoinWire W).OMap ([wire, wireDual] ++ ([wire, wireDual] ++ [wireDual]))
              ([wire, wireDual] ++ ([wireDual] ++ [wire, wireDual]))))
  /-- The passage past `V`, on the neutral range, is natural for the product of the neutral range. -/
  mul_wire :
    ocomp (adjoinWire_laws laws hW)
        (ocomp (adjoinWire_laws laws hW) ρV
          (otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wire])))
        (otensor (adjoinWire_laws laws hW)
          (ocomp (adjoinWire_laws laws hW) (supportMul (laws := laws) hW) (otensor (adjoinWire_laws laws hW) P P))
          (oid (adjoinWire_laws laws hW) [wire])) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) (supportMul (laws := laws) hW))
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW)
            (ocomp (adjoinWire_laws laws hW) ρV
              (otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wire])))
            (oid (adjoinWire_laws laws hW) [wire, wireDual]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wire, wireDual])
              (([wire] ++ [wire, wireDual]) ++ [wire, wireDual]))
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual])
            (ocomp (adjoinWire_laws laws hW) ρV
              (otensor (adjoinWire_laws laws hW) P (oid (adjoinWire_laws laws hW) [wire]))) :
            (R.adjoinWire W).OMap ([wire, wireDual] ++ ([wire, wireDual] ++ [wire]))
              ([wire, wireDual] ++ ([wire] ++ [wire, wireDual]))))

section Idem

variable {S : RecordDatum L} (xS : S.Laws) {u : List (Fin S.letters)} {Q : S.OMap u u}

/-- `(Q ⊗ 1)(Q ⊗ 1) = Q ⊗ 1` for an idempotent bimodule map `Q`. -/
theorem otensor_oid_idem (hQ : S.OBimod xS Q) (hQidem : ocomp xS Q Q = Q) (x : List (Fin S.letters)) :
    ocomp xS (otensor xS Q (oid xS x)) (otensor xS Q (oid xS x)) = otensor xS Q (oid xS x) := by
  rw [← otensor_ocomp_oid _ _ hQ, hQidem]

/-- `(1 ⊗ Q)(1 ⊗ Q) = 1 ⊗ Q` for an idempotent bimodule map `Q`. -/
theorem oid_otensor_idem (hQ : S.OBimod xS Q) (hQidem : ocomp xS Q Q = Q) (x : List (Fin S.letters)) :
    ocomp xS (otensor xS (oid xS x) Q) (otensor xS (oid xS x) Q) = otensor xS (oid xS x) Q := by
  rw [← oid_otensor_ocomp _ _ hQ, hQidem]

end Idem

section Cable

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- The cap of `V` on the word `[V^v, V]`. -/
def wireCapV : (R.adjoinWire W).OMap [wireDual, wire] [] := ocap (adjoinWire_laws laws hW) wire

/-- The cap of `V^v` on the word `[V, V^v]`. -/
def wireCapD : (R.adjoinWire W).OMap [wire, wireDual] [] := ocap (adjoinWire_laws laws hW) wireDual

/-- The wire cap is a bimodule map. -/
theorem obimod_wireCapV : (R.adjoinWire W).OBimod xl (wireCapV (laws := laws) hW) := obimod_ocap xl V

/-- The dual wire cap is a bimodule map. -/
theorem obimod_wireCapD : (R.adjoinWire W).OBimod xl (wireCapD (laws := laws) hW) := obimod_ocap xl D

/-- **The pivotal bend of `V^v` against `V`**: when the cap of `V` is the conjugate of the cup of `V^v`, the adjoint of
the cup of `V^v` is the cap of `V`. -/
theorem oadj_wireCupD (h : ∀ y x : Fin W.dim, W.cap () (y, (x, ())) = R.conj (W.cupDual (y, (x, ())) ())) :
    oadj xl (wireCupD (laws := laws) hW) = wireCapV (laws := laws) hW := by
  have hm : (R.adjoinWire W).adj ((R.adjoinWire W).cup wireDual) = (R.adjoinWire W).cap wire := by
    ext ⟨⟩ ⟨y, x, ⟨⟩⟩
    exact (h y x).symm
  show oadj xl (ocomplete xl ((R.adjoinWire W).cup wireDual)) = ocomplete xl ((R.adjoinWire W).cap wire)
  rw [oadj_ocomplete, hm]
  all_goals exact rfl

/-- **The pivotal bend of `V` against `V^v`**: when the cap of `V^v` is the conjugate of the cup of `V`, the adjoint of
the cup of `V` is the cap of `V^v`. -/
theorem oadj_wireCupV (h : ∀ x y : Fin W.dim, W.capDual () (x, (y, ())) = R.conj (W.cup (x, (y, ())) ())) :
    oadj xl (wireCupV (laws := laws) hW) = wireCapD (laws := laws) hW := by
  have hm : (R.adjoinWire W).adj ((R.adjoinWire W).cup wire) = (R.adjoinWire W).cap wireDual := by
    ext ⟨⟩ ⟨x, y, ⟨⟩⟩
    exact (h x y).symm
  show oadj xl (ocomplete xl ((R.adjoinWire W).cup wire)) = ocomplete xl ((R.adjoinWire W).cap wireDual)
  rw [oadj_ocomplete, hm]
  all_goals exact rfl

variable {hW}

/-- **The passage of `[V, V^v]` past a word of two letters**, cabled: first past `x`, then past `y`. -/
def passCable {x y : Fin (R.letters + 2)} (px : (R.adjoinWire W).OMap ([wire, wireDual] ++ [x]) ([x] ++ [wire, wireDual]))
    (py : (R.adjoinWire W).OMap ([wire, wireDual] ++ [y]) ([y] ++ [wire, wireDual])) :
    (R.adjoinWire W).OMap [wire, wireDual, x, y] [x, y, wire, wireDual] :=
  ocomp xl (u := [V, D, x, y]) (v := [x, V, D, y]) (w := [x, y, V, D])
    (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [y, V, D]) (oid xl [x]) py)
    (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) px (oid xl [y]))

variable {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}

/-- **The cabled passage is an isometry on the range of `Q`**: `T^† T = Q ⊗ 1`, from the two passages. -/
theorem passCable_iso {x y : Fin (R.letters + 2)}
    {px : (R.adjoinWire W).OMap ([wire, wireDual] ++ [x]) ([x] ++ [wire, wireDual])}
    {py : (R.adjoinWire W).OMap ([wire, wireDual] ++ [y]) ([y] ++ [wire, wireDual])}
    (hpx : (R.adjoinWire W).OBimod xl px) (hpy : (R.adjoinWire W).OBimod xl py)
    (isox : ocomp xl (oadj xl px) px = otensor xl Q (oid xl [x]))
    (isoy : ocomp xl (oadj xl py) py = otensor xl Q (oid xl [y]))
    (outx : ocomp xl (otensor xl (oid xl [x]) Q) px = px) :
    ocomp xl (u := [V, D, x, y]) (v := [x, y, V, D]) (w := [V, D, x, y])
        (oadj xl (passCable (laws := laws) (hW := hW) px py)) (passCable (laws := laws) (hW := hW) px py) =
      otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := [x, y]) Q (oid xl [x, y]) := by
  have hpxd := obimod_oadj _ hpx
  have hpyd := obimod_oadj _ hpy
  have eA : oadj xl (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [y, V, D]) (oid xl [x]) py) =
      otensor xl (u := [x]) (v := [x]) (u' := [y, V, D]) (v' := [V, D, y]) (oid xl [x]) (oadj xl py) := by
    rw [oadj_otensor xl _ _ (olin_oid _) hpy.2.1, oadj_oid]
  have eB : oadj xl (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) px (oid xl [y])) =
      otensor xl (u := [x, V, D]) (v := [V, D, x]) (u' := [y]) (v' := [y]) (oadj xl px) (oid xl [y]) := by
    rw [oadj_otensor xl _ _ hpx.2.2 (obimod_oid _ _).2.1, oadj_oid]
  have eAA : ocomp xl (u := [x, V, D, y]) (v := [x, y, V, D]) (w := [x, V, D, y])
      (otensor xl (u := [x]) (v := [x]) (u' := [y, V, D]) (v' := [V, D, y]) (oid xl [x]) (oadj xl py))
      (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [y, V, D]) (oid xl [x]) py) =
      otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [V, D, y]) (oid xl [x])
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [y]) (v' := [y]) Q (oid xl [y])) := by
    rw [← oid_otensor_ocomp _ _ hpyd, isoy]
  have eQ : (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [V, D, y]) (oid xl [x])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [y]) (v' := [y]) Q (oid xl [y]))) =
      otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [y]) (v' := [y])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) Q) (oid xl [y]) :=
    eq_of_heq (heq_otensor_assoc (oid xl [x]) Q (oid xl [y])).symm
  have eB2 : ocomp xl (u := [V, D, x, y]) (v := [x, V, D, y]) (w := [x, V, D, y])
      (otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [y]) (v' := [y])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) Q) (oid xl [y]))
      (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) px (oid xl [y])) =
      otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) px (oid xl [y]) := by
    rw [← otensor_ocomp_oid _ _ hpx, outx]
  have eBB : ocomp xl (u := [V, D, x, y]) (v := [x, V, D, y]) (w := [V, D, x, y])
      (otensor xl (u := [x, V, D]) (v := [V, D, x]) (u' := [y]) (v' := [y]) (oadj xl px) (oid xl [y]))
      (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) px (oid xl [y])) =
      otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := [x, y]) Q (oid xl [x, y]) := by
    rw [← otensor_ocomp_oid _ _ hpx, isox]
    exact eq_of_heq ((heq_otensor_assoc Q (oid xl [x]) (oid xl [y])).trans
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid xl [x] [y]))))
  unfold passCable
  rw [oadj_ocomp, eA, eB, ← ocomp_assoc, ocomp_assoc xl _ (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y])
    (v' := [y, V, D]) (oid xl [x]) py) _, eAA, eQ, eB2, eBB]

/-- **A cap passes the range of `Q` when the corresponding cup does**: from `T (Q ⊗ c) = c ⊗ Q`, `c^† = k` and
`T^† T = Q ⊗ 1`, `Q ⊗ k = (k ⊗ Q) T`. -/
theorem cap_of_cup_cable {x y : Fin (R.letters + 2)} (T : (R.adjoinWire W).OMap [wire, wireDual, x, y] [x, y, wire, wireDual])
    (c : (R.adjoinWire W).OMap [] [x, y]) (k : (R.adjoinWire W).OMap [x, y] [])
    (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) (hQadj : oadj xl Q = Q)
    (hc : (R.adjoinWire W).OBimod xl c) (hk : (R.adjoinWire W).OBimod xl k) (hpiv : oadj xl c = k)
    (hcup : ocomp xl (u := [V, D]) (v := [V, D, x, y]) (w := [x, y, V, D]) T
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) Q c) =
      otensor xl (u := []) (v := [x, y]) (u' := [V, D]) (v' := [V, D]) c Q)
    (hiso : ocomp xl (u := [V, D, x, y]) (v := [x, y, V, D]) (w := [V, D, x, y]) (oadj xl T) T =
      otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := [x, y]) Q (oid xl [x, y])) :
    otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := []) Q k =
      ocomp xl (u := [V, D, x, y]) (v := [x, y, V, D]) (w := [V, D])
        (otensor xl (u := [x, y]) (v := []) (u' := [V, D]) (v' := [V, D]) k Q) T := by
  have h : ocomp xl (u := [x, y, V, D]) (v := [V, D, x, y]) (w := [V, D])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := []) Q k) (oadj xl T) =
      otensor xl (u := [x, y]) (v := []) (u' := [V, D]) (v' := [V, D]) k Q := by
    have h0 := congrArg (oadj xl) hcup
    rw [oadj_ocomp, oadj_otensor xl _ _ hQ.2.2 hc.2.1, hQadj, hpiv, oadj_otensor xl _ _ hc.2.2 hQ.2.1, hpiv,
      hQadj] at h0
    exact h0
  calc _ = ocomp xl (u := [V, D, x, y]) (v := [V, D, x, y]) (w := [V, D])
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := []) Q k)
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := [x, y]) Q (oid xl [x, y])) := by
        rw [otensor_ocomp_obimod xl _ _ _ _ hQ hk, hQidem, ocomp_oid_right]
    _ = _ := by rw [← hiso, ocomp_assoc, h]

/-- The cabled passage of two copies of `[V, V^v]` past `x`, preceded by `1_x ⊗ P ⊗ P`, is the cabled passage of the
restrictions `ρ (P ⊗ 1)`, when `ρ (P ⊗ 1) = (1 ⊗ P) ρ`. -/
theorem cable_proj_pair (x : Fin (R.letters + 2)) {ρ : (R.adjoinWire W).OMap [wire, wireDual, x] [x, wire, wireDual]}
    {P : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (hρ : (R.adjoinWire W).OBimod xl ρ) (hP : (R.adjoinWire W).OBimod xl P)
    (hpass : ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x])) =
      ocomp xl (u := [V, D, x]) (v := [x, V, D]) (w := [x, V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) P) ρ) :
    ocomp xl (u := [V, D, V, D, x]) (v := [x, V, D, V, D]) (w := [x, V, D, V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D, V, D]) (v' := [V, D, V, D]) (oid xl [x])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P))
        (ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
          (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) ρ (oid xl [V, D]))
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D]) ρ)) =
      ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
        (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
          (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))) (oid xl [V, D]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D])
          (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x])))) := by
  have h1P : (R.adjoinWire W).OBimod xl (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) P) :=
    obimod_otensor (obimod_oid _ _) hP
  -- `1_x ⊗ (P ⊗ P) = ((1_x ⊗ P) ⊗ 1)(1 ⊗ P)`
  have e1 : otensor xl (u := [x]) (v := [x]) (u' := [V, D, V, D]) (v' := [V, D, V, D]) (oid xl [x])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P) =
      ocomp xl (u := [x, V, D, V, D]) (v := [x, V, D, V, D]) (w := [x, V, D, V, D])
        (otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
          (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) P) (oid xl [V, D]))
        (otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) (oid xl [x, V, D]) P) := by
    rw [ocomp_otensor_oid_oid_otensor _ _ hP]
    exact eq_of_heq (heq_otensor_assoc (oid xl [x]) P P).symm
  -- `(1 ⊗ P)(ρ ⊗ 1) = ρ ⊗ P`
  have e2 : ocomp xl (u := [V, D, x, V, D]) (v := [x, V, D, V, D]) (w := [x, V, D, V, D])
      (otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) (oid xl [x, V, D]) P)
      (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) ρ (oid xl [V, D])) =
      otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) ρ P :=
    ocomp_oid_otensor_otensor_oid _ _ hρ hP
  -- `((1_x ⊗ P) ⊗ 1)(ρ ⊗ P) = (ρ (P ⊗ 1)) ⊗ P`
  have e3 : ocomp xl (u := [V, D, x, V, D]) (v := [x, V, D, V, D]) (w := [x, V, D, V, D])
      (otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) P) (oid xl [V, D]))
      (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) ρ P) =
      otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
        (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))) P := by
    rw [otensor_ocomp_obimod xl _ _ _ _ hρ (obimod_oid _ _), ocomp_oid_left xl _ hP.1, hpass]
  -- `(A ⊗ P)(1 ⊗ ρ) = (A ⊗ 1)(1 ⊗ (1_x ⊗ P) ρ)`
  have e4 : (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
        (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))) P) =
      ocomp xl (u := [V, D, x, V, D]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
        (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
          (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))) (oid xl [V, D]))
        (otensor xl (u := [V, D, x]) (v := [V, D, x]) (u' := [V, D]) (v' := [V, D]) (oid xl [V, D, x]) P) :=
    (ocomp_otensor_oid_oid_otensor _ _ hP).symm
  -- `(1_{V D x} ⊗ P)(1_{V D} ⊗ ρ) = 1_{V D} ⊗ (1_x ⊗ P) ρ`
  have e5 : ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [V, D, x, V, D])
      (otensor xl (u := [V, D, x]) (v := [V, D, x]) (u' := [V, D]) (v' := [V, D]) (oid xl [V, D, x]) P)
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D]) ρ) =
      otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D])
        (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))) := by
    have ea : (otensor xl (u := [V, D, x]) (v := [V, D, x]) (u' := [V, D]) (v' := [V, D]) (oid xl [V, D, x]) P) =
        otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, V, D]) (v' := [x, V, D]) (oid xl [V, D])
          (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) P) := by
      refine eq_of_heq ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [V, D] [x])).symm HEq.rfl).trans ?_)
      exact heq_otensor_assoc (oid xl [V, D]) (oid xl [x]) P
    rw [ea, ← oid_otensor_ocomp _ _ h1P, hpass]
  rw [ocomp_assoc, e1, ← ocomp_assoc xl _ (otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
    (oid xl [x, V, D]) P) _, e2, e3, e4, ← ocomp_assoc, e5]

/-- **The passage of the restriction is natural for the product of the neutral range**
(`SupportPassages.mul_wire`, `mul_dual`): from `ρ (P ⊗ 1) = (1 ⊗ P) ρ`, the closure `P μ (P ⊗ P) = μ (P ⊗ P)` of the
range under the product, and the naturality of `ρ` for `μ (P ⊗ P)`. -/
theorem support_mul_of_natural (x : Fin (R.letters + 2))
    {ρ : (R.adjoinWire W).OMap [wire, wireDual, x] [x, wire, wireDual]}
    {P : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (hρ : (R.adjoinWire W).OBimod xl ρ) (hP : (R.adjoinWire W).OBimod xl P)
    (hpass : ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x])) =
      ocomp xl (u := [V, D, x]) (v := [x, V, D]) (w := [x, V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) P) ρ)
    (hclos : ocomp xl (u := [V, D, V, D]) (v := [V, D]) (w := [V, D]) P
        (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P)) =
      ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P))
    (hnat : ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
        (otensor xl (u := [V, D, V, D]) (v := [V, D]) (u' := [x]) (v' := [x])
          (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P)) (oid xl [x])) =
      ocomp xl (u := [V, D, V, D, x]) (v := [x, V, D, V, D]) (w := [x, V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D, V, D]) (v' := [V, D]) (oid xl [x])
          (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P)))
        (ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
          (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) ρ (oid xl [V, D]))
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D]) ρ))) :
    ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x]) (w := [x, V, D])
        (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x])))
        (otensor xl (u := [V, D, V, D]) (v := [V, D]) (u' := [x]) (v' := [x])
          (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P)) (oid xl [x])) =
      ocomp xl (u := [V, D, V, D, x]) (v := [x, V, D, V, D]) (w := [x, V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D, V, D]) (v' := [V, D]) (oid xl [x]) (supportMul (laws := laws) hW))
        (ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
          (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D])
            (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
              (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))) (oid xl [V, D]))
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D])
            (ocomp xl (u := [V, D, x]) (v := [V, D, x]) (w := [x, V, D]) ρ
              (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) P (oid xl [x]))))) := by
  have hμ : (R.adjoinWire W).OBimod xl (supportMul (laws := laws) hW) :=
    obimod_otensor (obimod_oid _ _) (obimod_otensor (obimod_ocap _ _) (obimod_oid _ _))
  have hμPP : (R.adjoinWire W).OBimod xl (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D])
      (supportMul (laws := laws) hW) (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) P P)) :=
    obimod_ocomp hμ (obimod_otensor hP hP)
  rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ hμPP, hclos, hnat, oid_otensor_ocomp _ _ hμ, ← ocomp_assoc,
    cable_proj_pair (laws := laws) (hW := hW) x hρ hP hpass]

end Cable

namespace NeutralWirePassages

variable {hW} (N : NeutralWirePassages (laws := laws) hW)
  {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- A projection below the neutral projection is fixed by it on both sides: `Q P = Q`. -/
theorem proj_P (hQadj : oadj xl Q = Q) (hPQ : ocomp xl N.P Q = Q) : ocomp xl Q N.P = Q := by
  have h := congrArg (oadj xl) hPQ
  rwa [oadj_ocomp, hQadj, N.P_adj] at h

/-- The support passage past `V`: the neutral passage on the range of `Q`. -/
def pV (Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]) :
    (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire]) ([wire] ++ [wire, wireDual]) :=
  ocomp xl N.ρV (otensor xl Q (oid xl [wire]))

/-- The support passage past `V^v`: the neutral passage on the range of `Q`. -/
def pD (Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]) :
    (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual]) :=
  ocomp xl N.ρD (otensor xl Q (oid xl [wireDual]))

/-- The passage `pV` of a bimodule map is a bimodule map. -/
theorem bimod_pV (hQ : (R.adjoinWire W).OBimod xl Q) : (R.adjoinWire W).OBimod xl (N.pV Q) :=
  obimod_ocomp N.bimod_wire (obimod_otensor hQ (obimod_oid _ _))

/-- The passage `pD` of a bimodule map is a bimodule map. -/
theorem bimod_pD (hQ : (R.adjoinWire W).OBimod xl Q) : (R.adjoinWire W).OBimod xl (N.pD Q) :=
  obimod_ocomp N.bimod_dual (obimod_otensor hQ (obimod_oid _ _))

/-- The passage `pV` absorbs the projection on its source. -/
theorem pV_proj (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) :
    ocomp xl (N.pV Q) (otensor xl Q (oid xl [wire])) = N.pV Q := by
  unfold pV
  rw [← ocomp_assoc, otensor_oid_idem xl hQ hQidem]

/-- The passage `pD` absorbs the projection on its source. -/
theorem pD_proj (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) :
    ocomp xl (N.pD Q) (otensor xl Q (oid xl [wireDual])) = N.pD Q := by
  unfold pD
  rw [← ocomp_assoc, otensor_oid_idem xl hQ hQidem]

/-- The passage `pV` absorbs the projection on its target. -/
theorem pV_proj_out (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q)
    (hnat : ocomp xl N.ρV (otensor xl Q (oid xl [wire])) = ocomp xl (otensor xl (oid xl [wire]) Q) N.ρV) :
    ocomp xl (otensor xl (oid xl [wire]) Q) (N.pV Q) = N.pV Q := by
  unfold pV
  rw [hnat, ocomp_assoc, oid_otensor_idem xl hQ hQidem]

/-- The passage `pD` absorbs the projection on its target. -/
theorem pD_proj_out (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q)
    (hnat : ocomp xl N.ρD (otensor xl Q (oid xl [wireDual])) = ocomp xl (otensor xl (oid xl [wireDual]) Q) N.ρD) :
    ocomp xl (otensor xl (oid xl [wireDual]) Q) (N.pD Q) = N.pD Q := by
  unfold pD
  rw [hnat, ocomp_assoc, oid_otensor_idem xl hQ hQidem]

/-- The adjoint of the support passage past `V`: `p^† = (Q ⊗ 1) ρ_V^†`. -/
theorem oadj_pV (hQ : (R.adjoinWire W).OBimod xl Q) (hQadj : oadj xl Q = Q) :
    oadj xl (N.pV Q) = ocomp xl (otensor xl Q (oid xl [wire])) (oadj xl N.ρV) := by
  unfold pV
  rw [oadj_ocomp, oadj_otensor xl _ _ hQ.2.2 (obimod_oid _ _).2.1, hQadj, oadj_oid]

/-- The adjoint of the support passage past `V^v`: `p^† = (Q ⊗ 1) ρ_D^†`. -/
theorem oadj_pD (hQ : (R.adjoinWire W).OBimod xl Q) (hQadj : oadj xl Q = Q) :
    oadj xl (N.pD Q) = ocomp xl (otensor xl Q (oid xl [wireDual])) (oadj xl N.ρD) := by
  unfold pD
  rw [oadj_ocomp, oadj_otensor xl _ _ hQ.2.2 (obimod_oid _ _).2.1, hQadj, oadj_oid]

/-- The passage `pV` of an idempotent is an isometry on its range. -/
theorem pV_iso (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) (hQadj : oadj xl Q = Q)
    (hPQ : ocomp xl N.P Q = Q) :
    ocomp xl (oadj xl (N.pV Q)) (N.pV Q) = otensor xl Q (oid xl [wire]) := by
  rw [N.oadj_pV hQ hQadj]
  unfold pV
  rw [← ocomp_assoc, ocomp_assoc xl (oadj xl N.ρV), N.iso_wire, ocomp_assoc,
    ← otensor_ocomp_oid _ _ N.P_bimod, N.proj_P hQadj hPQ, otensor_oid_idem xl hQ hQidem]

/-- The passage `pD` of an idempotent is an isometry on its range. -/
theorem pD_iso (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) (hQadj : oadj xl Q = Q)
    (hPQ : ocomp xl N.P Q = Q) :
    ocomp xl (oadj xl (N.pD Q)) (N.pD Q) = otensor xl Q (oid xl [wireDual]) := by
  rw [N.oadj_pD hQ hQadj]
  unfold pD
  rw [← ocomp_assoc, ocomp_assoc xl (oadj xl N.ρD), N.iso_dual, ocomp_assoc,
    ← otensor_ocomp_oid _ _ N.P_bimod, N.proj_P hQadj hPQ, otensor_oid_idem xl hQ hQidem]

/-- `((Q ⊗ 1_x) ⊗ 1_y)(Q ⊗ c) = Q ⊗ c` for a cup `c : [] → [x, y]`. -/
theorem proj_otensor_cup (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q)
    (x y : Fin (R.letters + 2)) (c : (R.adjoinWire W).OMap [] [x, y]) (hc : (R.adjoinWire W).LeftLinear c) :
    ocomp xl (u := [V, D]) (v := [V, D, x, y]) (w := [V, D, x, y])
        (otensor xl (u := [V, D, x]) (v := [V, D, x]) (u' := [y]) (v' := [y])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) Q (oid xl [x])) (oid xl [y]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) Q c) =
      otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) Q c := by
  have e : (otensor xl (u := [V, D, x]) (v := [V, D, x]) (u' := [y]) (v' := [y])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) Q (oid xl [x])) (oid xl [y])) =
      otensor xl (u := [V, D]) (v := [V, D]) (u' := [x, y]) (v' := [x, y]) Q (oid xl [x, y]) :=
    eq_of_heq ((heq_otensor_assoc Q (oid xl [x]) (oid xl [y])).trans
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid xl [x] [y]))))
  rw [e, otensor_ocomp_obimod xl _ _ _ _ hQ (obimod_oid _ _), hQidem, ocomp_oid_left xl _ hc]

/-- `(1_x ⊗ (Q ⊗ 1_y))(ρ ⊗ 1_y) = (ρ ⊗ 1_y)((Q ⊗ 1_x) ⊗ 1_y)` for a passage `ρ` past `x` passing the range of
`Q`. -/
theorem passage_proj_swap (hQ : (R.adjoinWire W).OBimod xl Q) (x y : Fin (R.letters + 2))
    (ρ : (R.adjoinWire W).OMap ([wire, wireDual] ++ [x]) ([x] ++ [wire, wireDual])) (hρ : (R.adjoinWire W).OBimod xl ρ)
    (hnat : ocomp xl ρ (otensor xl Q (oid xl [x])) = ocomp xl (otensor xl (oid xl [x]) Q) ρ) :
    ocomp xl (u := [V, D, x, y]) (v := [x, V, D, y]) (w := [x, V, D, y])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [V, D, y]) (oid xl [x])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [y]) (v' := [y]) Q (oid xl [y])))
        (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) ρ (oid xl [y])) =
      ocomp xl (u := [V, D, x, y]) (v := [V, D, x, y]) (w := [x, V, D, y])
        (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [y]) (v' := [y]) ρ (oid xl [y]))
        (otensor xl (u := [V, D, x]) (v := [V, D, x]) (u' := [y]) (v' := [y])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [x]) (v' := [x]) Q (oid xl [x])) (oid xl [y])) := by
  have e : (otensor xl (u := [x]) (v := [x]) (u' := [V, D, y]) (v' := [V, D, y]) (oid xl [x])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [y]) (v' := [y]) Q (oid xl [y]))) =
      otensor xl (u := [x, V, D]) (v := [x, V, D]) (u' := [y]) (v' := [y])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D]) (v' := [V, D]) (oid xl [x]) Q) (oid xl [y]) :=
    eq_of_heq (heq_otensor_assoc (oid xl [x]) Q (oid xl [y])).symm
  rw [e, ← otensor_ocomp_oid _ _ hρ, ← hnat, otensor_ocomp_oid _ _ (obimod_otensor hQ (obimod_oid _ _))]

/-- `Q ⊗ c = (P ⊗ c) Q` for a cup `c : [] → [x, y]`, `Q` below `P`. -/
theorem otensor_cup_eq (hQ : (R.adjoinWire W).OBimod xl Q) (hPQ : ocomp xl N.P Q = Q)
    (x y : Fin (R.letters + 2)) (c : (R.adjoinWire W).OMap [] [x, y]) (hc : (R.adjoinWire W).OBimod xl c) :
    (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) Q c) =
      ocomp xl (u := [V, D]) (v := [V, D]) (w := [V, D, x, y])
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) N.P c) Q := by
  have e : (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := []) Q (oid xl []) :
      (R.adjoinWire W).OMap [V, D] [V, D]) = Q := (otensor_oid_nil xl Q hQ.1).trans rfl
  calc _ = otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) (ocomp xl N.P Q)
        (ocomp xl c (oid xl [])) := by rw [hPQ, ocomp_oid_right]
    _ = ocomp xl (u := [V, D]) (v := [V, D]) (w := [V, D, x, y])
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [x, y]) N.P c)
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := []) Q (oid xl [])) :=
        (otensor_ocomp_obimod xl _ _ _ _ hQ hc).symm
    _ = _ := congrArg _ e

/-- `(c ⊗ P) Q = c ⊗ Q` for a cup `c : [] → [x, y]`, `Q` below `P`. -/
theorem cup_otensor_proj (hQ : (R.adjoinWire W).OBimod xl Q) (hPQ : ocomp xl N.P Q = Q)
    (x y : Fin (R.letters + 2)) (c : (R.adjoinWire W).OMap [] [x, y]) :
    ocomp xl (u := [V, D]) (v := [V, D]) (w := [x, y, V, D])
        (otensor xl (u := []) (v := [x, y]) (u' := [V, D]) (v' := [V, D]) c N.P) Q =
      otensor xl (u := []) (v := [x, y]) (u' := [V, D]) (v' := [V, D]) c Q := by
  have e : (otensor xl (u := []) (v := []) (u' := [V, D]) (v' := [V, D]) (oid xl []) Q :
      (R.adjoinWire W).OMap [V, D] [V, D]) = Q := oid_nil_otensor xl Q hQ.1
  calc _ = ocomp xl (u := [V, D]) (v := [V, D]) (w := [x, y, V, D])
        (otensor xl (u := []) (v := [x, y]) (u' := [V, D]) (v' := [V, D]) c N.P)
        (otensor xl (u := []) (v := []) (u' := [V, D]) (v' := [V, D]) (oid xl []) Q) := congrArg _ e.symm
    _ = otensor xl (u := []) (v := [x, y]) (u' := [V, D]) (v' := [V, D]) (ocomp xl c (oid xl []))
        (ocomp xl N.P Q) := otensor_ocomp_obimod xl _ _ _ _ (obimod_oid _ _) N.P_bimod
    _ = _ := by rw [ocomp_oid_right, hPQ]

/-- **The cup of `V^v` passes the range of `Q`** (`SupportPassages.cup_dual`). -/
theorem support_cup_dual (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q)
    (hPQ : ocomp xl N.P Q = Q)
    (hnatD : ocomp xl N.ρD (otensor xl Q (oid xl [wireDual])) = ocomp xl (otensor xl (oid xl [wireDual]) Q) N.ρD) :
    ocomp xl
        (otensor xl (oid xl [wireDual]) (N.pV Q) :
          (R.adjoinWire W).OMap ([wireDual] ++ ([wire, wireDual] ++ [wire]))
            ([wireDual] ++ ([wire] ++ [wire, wireDual])))
      (ocomp xl
        (otensor xl (N.pD Q) (oid xl [wire]) :
          (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire])
            (([wireDual] ++ [wire, wireDual]) ++ [wire]))
        (otensor xl Q (ocup xl wireDual) :
          (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wireDual, wire]))) =
      (otensor xl (ocup xl wireDual) Q :
        (R.adjoinWire W).OMap [wire, wireDual] ([wireDual, wire] ++ [wire, wireDual])) := by
  have hQ1 : (R.adjoinWire W).OBimod xl
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [D]) (v' := [D]) Q (oid xl [D])) :=
    obimod_otensor hQ (obimod_oid _ _)
  have s1 : (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) (N.pD Q) (oid xl [V])) =
      ocomp xl (u := [V, D, D, V]) (v := [V, D, D, V]) (w := [D, V, D, V])
        (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) N.ρD (oid xl [V]))
        (otensor xl (u := [V, D, D]) (v := [V, D, D]) (u' := [V]) (v' := [V])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [D]) (v' := [D]) Q (oid xl [D])) (oid xl [V])) :=
    otensor_ocomp_oid N.ρD _ hQ1 [V]
  have s3 : (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) (N.pV Q)) =
      ocomp xl (u := [D, V, D, V]) (v := [D, V, D, V]) (w := [D, V, V, D])
        (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) N.ρV)
        (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, D, V]) (oid xl [D])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V]) (v' := [V]) Q (oid xl [V]))) :=
    oid_otensor_ocomp N.ρV _ N.bimod_wire [D]
  have s2 := proj_otensor_cup (laws := laws) (hW := hW) hQ hQidem D V (wireCupD (laws := laws) hW)
    (obimod_wireCupD hW).1
  have s4 := passage_proj_swap (laws := laws) (hW := hW) hQ D V N.ρD N.bimod_dual hnatD
  have s5 := N.otensor_cup_eq hQ hPQ D V (wireCupD (laws := laws) hW) (obimod_wireCupD hW)
  have s7 := N.cup_otensor_proj hQ hPQ D V (wireCupD (laws := laws) hW)
  have s6 : ocomp xl (u := [V, D]) (v := [D, V, D, V]) (w := [D, V, V, D])
      (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) N.ρV)
      (ocomp xl (u := [V, D]) (v := [V, D, D, V]) (w := [D, V, D, V])
        (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) N.ρD (oid xl [V]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [D, V]) N.P (wireCupD (laws := laws) hW))) =
      otensor xl (u := []) (v := [D, V]) (u' := [V, D]) (v' := [V, D]) (wireCupD (laws := laws) hW) N.P :=
    N.cup_dual
  show ocomp xl (u := [V, D]) (v := [D, V, D, V]) (w := [D, V, V, D])
      (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) (N.pV Q))
      (ocomp xl (u := [V, D]) (v := [V, D, D, V]) (w := [D, V, D, V])
        (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) (N.pD Q) (oid xl [V]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [D, V]) Q (wireCupD (laws := laws) hW))) =
    otensor xl (u := []) (v := [D, V]) (u' := [V, D]) (v' := [V, D]) (wireCupD (laws := laws) hW) Q
  rw [s1, s3, ← ocomp_assoc, ← ocomp_assoc, s2,
    ocomp_assoc xl (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, D, V]) (oid xl [D])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V]) (v' := [V]) Q (oid xl [V])))
      (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) N.ρD (oid xl [V])), s4,
    ← ocomp_assoc, s2, s5,
    ocomp_assoc xl (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) N.ρD (oid xl [V]))
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [D, V]) N.P (wireCupD (laws := laws) hW)) Q,
    ocomp_assoc xl (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) N.ρV), s6, s7]

/-- **The cup of `V` passes the range of `Q`** (`SupportPassages.cup_wire`). -/
theorem support_cup_wire (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q)
    (hPQ : ocomp xl N.P Q = Q)
    (hnatV : ocomp xl N.ρV (otensor xl Q (oid xl [wire])) = ocomp xl (otensor xl (oid xl [wire]) Q) N.ρV) :
    ocomp xl
        (otensor xl (oid xl [wire]) (N.pD Q) :
          (R.adjoinWire W).OMap ([wire] ++ ([wire, wireDual] ++ [wireDual]))
            ([wire] ++ ([wireDual] ++ [wire, wireDual])))
      (ocomp xl
        (otensor xl (N.pV Q) (oid xl [wireDual]) :
          (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wireDual])
            (([wire] ++ [wire, wireDual]) ++ [wireDual]))
        (otensor xl Q (ocup xl wire) :
          (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wire, wireDual]))) =
      (otensor xl (ocup xl wire) Q :
        (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wire, wireDual])) := by
  have hQ1 : (R.adjoinWire W).OBimod xl
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V]) (v' := [V]) Q (oid xl [V])) :=
    obimod_otensor hQ (obimod_oid _ _)
  have s1 : (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) (N.pV Q) (oid xl [D])) =
      ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, V, D, D])
        (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) N.ρV (oid xl [D]))
        (otensor xl (u := [V, D, V]) (v := [V, D, V]) (u' := [D]) (v' := [D])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V]) (v' := [V]) Q (oid xl [V])) (oid xl [D])) :=
    otensor_ocomp_oid N.ρV _ hQ1 [D]
  have s3 : (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) (N.pD Q)) =
      ocomp xl (u := [V, V, D, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
        (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) N.ρD)
        (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [V, D, D]) (oid xl [V])
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [D]) (v' := [D]) Q (oid xl [D]))) :=
    oid_otensor_ocomp N.ρD _ N.bimod_dual [V]
  have s2 := proj_otensor_cup (laws := laws) (hW := hW) hQ hQidem V D (wireCupV (laws := laws) hW)
    (obimod_wireCupV hW).1
  have s4 := passage_proj_swap (laws := laws) (hW := hW) hQ V D N.ρV N.bimod_wire hnatV
  have s5 := N.otensor_cup_eq hQ hPQ V D (wireCupV (laws := laws) hW) (obimod_wireCupV hW)
  have s7 := N.cup_otensor_proj hQ hPQ V D (wireCupV (laws := laws) hW)
  have s6 : ocomp xl (u := [V, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
      (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) N.ρD)
      (ocomp xl (u := [V, D]) (v := [V, D, V, D]) (w := [V, V, D, D])
        (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) N.ρV (oid xl [D]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [V, D]) N.P (wireCupV (laws := laws) hW))) =
      otensor xl (u := []) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) (wireCupV (laws := laws) hW) N.P :=
    N.cup_wire
  show ocomp xl (u := [V, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
      (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) (N.pD Q))
      (ocomp xl (u := [V, D]) (v := [V, D, V, D]) (w := [V, V, D, D])
        (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) (N.pV Q) (oid xl [D]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [V, D]) Q (wireCupV (laws := laws) hW))) =
    otensor xl (u := []) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) (wireCupV (laws := laws) hW) Q
  rw [s1, s3, ← ocomp_assoc, ← ocomp_assoc, s2,
    ocomp_assoc xl (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [V, D, D]) (oid xl [V])
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := [D]) (v' := [D]) Q (oid xl [D])))
      (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) N.ρV (oid xl [D])), s4,
    ← ocomp_assoc, s2, s5,
    ocomp_assoc xl (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) N.ρV (oid xl [D]))
      (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [V, D]) N.P (wireCupV (laws := laws) hW)) Q,
    ocomp_assoc xl (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) N.ρD), s6, s7]

/-- **The cap of `V` passes the range of `Q`** (`SupportPassages.cap_wire`) when the adjoint of the cup of `V^v` is
the cap of `V` (pivotal bends). -/
theorem support_cap_wire (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) (hQadj : oadj xl Q = Q)
    (hPQ : ocomp xl N.P Q = Q)
    (hnatD : ocomp xl N.ρD (otensor xl Q (oid xl [wireDual])) = ocomp xl (otensor xl (oid xl [wireDual]) Q) N.ρD)
    (hpiv : oadj xl (wireCupD (laws := laws) hW) = wireCapV (laws := laws) hW) :
    (otensor xl Q (ocap xl wire) :
        (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual, wire]) [wire, wireDual]) =
      ocomp xl
        (otensor xl (ocap xl wire) Q :
          (R.adjoinWire W).OMap ([wireDual, wire] ++ [wire, wireDual]) [wire, wireDual])
        (ocomp xl
          (otensor xl (oid xl [wireDual]) (N.pV Q) :
            (R.adjoinWire W).OMap ([wireDual] ++ ([wire, wireDual] ++ [wire]))
              ([wireDual] ++ ([wire] ++ [wire, wireDual])))
          (otensor xl (N.pD Q) (oid xl [wire]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire])
              (([wireDual] ++ [wire, wireDual]) ++ [wire]))) := by
  have hcup := N.support_cup_dual hQ hQidem hPQ hnatD
  have hiso := passCable_iso (laws := laws) (hW := hW) (x := D) (y := V) (N.bimod_pD hQ) (N.bimod_pV hQ)
    (N.pD_iso hQ hQidem hQadj hPQ) (N.pV_iso hQ hQidem hQadj hPQ) (N.pD_proj_out hQ hQidem hnatD)
  exact cap_of_cup_cable (laws := laws) (hW := hW) (x := D) (y := V)
    (passCable (laws := laws) (hW := hW) (N.pD Q) (N.pV Q)) (wireCupD (laws := laws) hW)
    (wireCapV (laws := laws) hW) hQ hQidem hQadj (obimod_wireCupD hW) (obimod_wireCapV hW) hpiv
    (by rw [passCable, ← ocomp_assoc]; exact hcup) hiso

/-- **The cap of `V^v` passes the range of `Q`** (`SupportPassages.cap_dual`) when the adjoint of the cup of `V` is
the cap of `V^v` (pivotal bends). -/
theorem support_cap_dual (hQ : (R.adjoinWire W).OBimod xl Q) (hQidem : ocomp xl Q Q = Q) (hQadj : oadj xl Q = Q)
    (hPQ : ocomp xl N.P Q = Q)
    (hnatV : ocomp xl N.ρV (otensor xl Q (oid xl [wire])) = ocomp xl (otensor xl (oid xl [wire]) Q) N.ρV)
    (hpiv : oadj xl (wireCupV (laws := laws) hW) = wireCapD (laws := laws) hW) :
    (otensor xl Q (ocap xl wireDual) :
        (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire, wireDual]) [wire, wireDual]) =
      ocomp xl
        (otensor xl (ocap xl wireDual) Q :
          (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire, wireDual]) [wire, wireDual])
        (ocomp xl
          (otensor xl (oid xl [wire]) (N.pD Q) :
            (R.adjoinWire W).OMap ([wire] ++ ([wire, wireDual] ++ [wireDual]))
              ([wire] ++ ([wireDual] ++ [wire, wireDual])))
          (otensor xl (N.pV Q) (oid xl [wireDual]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wireDual])
              (([wire] ++ [wire, wireDual]) ++ [wireDual]))) := by
  have hcup := N.support_cup_wire hQ hQidem hPQ hnatV
  have hiso := passCable_iso (laws := laws) (hW := hW) (x := V) (y := D) (N.bimod_pV hQ) (N.bimod_pD hQ)
    (N.pV_iso hQ hQidem hQadj hPQ) (N.pD_iso hQ hQidem hQadj hPQ) (N.pV_proj_out hQ hQidem hnatV)
  exact cap_of_cup_cable (laws := laws) (hW := hW) (x := V) (y := D)
    (passCable (laws := laws) (hW := hW) (N.pV Q) (N.pD Q)) (wireCupV (laws := laws) hW)
    (wireCapD (laws := laws) hW) hQ hQidem hQadj (obimod_wireCupV hW) (obimod_wireCapD hW) hpiv
    (by rw [passCable, ← ocomp_assoc]; exact hcup) hiso

/-- **The neutral passage past `V` passes the neutral range**: `ρ_V (P ⊗ 1) = (1 ⊗ P) ρ_V`, both being
`ρ_V ρ_V^† ρ_V`. -/
theorem pass_P_wire :
    ocomp xl N.ρV (otensor xl N.P (oid xl [wire])) = ocomp xl (otensor xl (oid xl [wire]) N.P) N.ρV := by
  rw [← N.iso_wire, ← N.coiso_wire, ocomp_assoc]

/-- **The neutral passage past `V^v` passes the neutral range**: `ρ_D (P ⊗ 1) = (1 ⊗ P) ρ_D`. -/
theorem pass_P_dual :
    ocomp xl N.ρD (otensor xl N.P (oid xl [wireDual])) = ocomp xl (otensor xl (oid xl [wireDual]) N.P) N.ρD := by
  rw [← N.iso_dual, ← N.coiso_dual, ocomp_assoc]

/-- **The support passages of the neutral range** (Section 15): the neutral passages restricted to the
neutral range `P`, the caps passing by the pivotal bends of the wire letters. -/
def support (hpivD : oadj xl (wireCupD (laws := laws) hW) = wireCapV (laws := laws) hW)
    (hpivV : oadj xl (wireCupV (laws := laws) hW) = wireCapD (laws := laws) hW) :
    SupportPassages (laws := laws) hW N.P where
  pV := N.pV N.P
  pD := N.pD N.P
  bimod_wire := N.bimod_pV N.P_bimod
  bimod_dual := N.bimod_pD N.P_bimod
  proj_wire := N.pV_proj N.P_bimod N.P_idem
  proj_dual := N.pD_proj N.P_bimod N.P_idem
  proj_out_wire := N.pV_proj_out N.P_bimod N.P_idem N.pass_P_wire
  proj_out_dual := N.pD_proj_out N.P_bimod N.P_idem N.pass_P_dual
  cup_dual := N.support_cup_dual N.P_bimod N.P_idem N.P_idem N.pass_P_dual
  cup_wire := N.support_cup_wire N.P_bimod N.P_idem N.P_idem N.pass_P_wire
  cap_wire := N.support_cap_wire N.P_bimod N.P_idem N.P_adj N.P_idem N.pass_P_dual hpivD
  cap_dual := N.support_cap_dual N.P_bimod N.P_idem N.P_adj N.P_idem N.pass_P_wire hpivV
  mul_dual := N.mul_dual
  mul_wire := N.mul_wire

end NeutralWirePassages

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
