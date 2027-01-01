module

public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product chart of a path

Lemma 15.17 (the endomorphism algebra of a word of pieces is the product of the transported
letter algebras, through the product chart), Lemma 15.24 (the nested identifications; the
passages are carried across the neutral tensors; the product of `H_T` is composition).

* `WholeLifts.lettersPass_phys`: the passages of the letters are natural for the readings of the neutral diagrams, in
  particular for the product of the whole algebra of a word.
* `RecordDatum.nestMul`: the composition of the bent endomorphisms of a path, the nested cap
  `1_T ⊗ cap_T ⊗ 1_{T^v}` between the two bent words.
* `WholeLifts.dualAct`: the action of the whole type of a piece on the dual letter, through its chart; the chart
  carries the product of the whole letter to it (`WholeLifts.chart_mul_dualAct`).
* `WholeLifts.pathChart_mul`: **the product chart**, `P_U m_U = ν_U (P_U ⊗ P_U)`, by induction on the path: the first
  letter is carried left past the rest by the crossings, the chart of the first piece turns its product into the action
  on the dual letter, and the cap of the first middle against the second chart passes the inverse passages.
* `RecordDatum.bendMap_nest`: the bend of the nested product of two states is the composition of their bends (the two
  caps of the middle words commute), from `RecordDatum.bendMap_nest_of_olin` for a left-linear, right-linear first
  state and a right-linear second state.
* `WholeLifts.act_stateMul`: **the action of the product of two states is the composition of their actions**,
  `act_U (m_U (x ⊗ y)) = act_U x ∘ act_U y`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The cabling of two passages is natural** for maps on the two words that the passages carry across. -/
theorem passStep_natural {H H' J J' : List (Fin R.letters)} {b : Fin R.letters} {p : R.OMap (H ++ [b]) ([b] ++ H)}
    {p' : R.OMap (H' ++ [b]) ([b] ++ H')} {q : R.OMap (J ++ [b]) ([b] ++ J)} {q' : R.OMap (J' ++ [b]) ([b] ++ J')}
    {f : R.OMap H H'} {g : R.OMap J J'} (hf : R.OBimod laws f) (hg : R.OBimod laws g) (hp : R.OBimod laws p)
    (hq' : R.OBimod laws q')
    (hpf : ocomp laws p' (otensor laws f (oid laws [b])) = ocomp laws (otensor laws (oid laws [b]) f) p)
    (hqg : ocomp laws q' (otensor laws g (oid laws [b])) = ocomp laws (otensor laws (oid laws [b]) g) q) :
    ocomp laws (passStep laws p' q') (otensor laws f (otensor laws g (oid laws [b]))) =
      ocomp laws (otensor laws (otensor laws (oid laws [b]) f) g) (passStep laws p q) := by
  have hfb : R.OBimod laws (otensor laws f (oid laws [b])) := obimod_otensor hf (obimod_oid laws _)
  have hbg : R.OBimod laws (otensor laws (oid laws [b]) g) := obimod_otensor (obimod_oid laws _) hg
  have e1 : ocomp laws (ocast R rfl (List.append_assoc H' [b] J').symm (otensor laws (oid laws H') q'))
        (otensor laws f (otensor laws g (oid laws [b]))) =
      ocomp laws (otensor laws (otensor laws f (oid laws [b])) g)
        (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) := by
    apply eq_of_heq
    refine (heq_ocomp rfl rfl (List.append_assoc H' [b] J') (heq_ocast _ _ _) HEq.rfl).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hf hq', ocomp_oid_left laws f hf.1, hqg]
    refine HEq.symm ((heq_ocomp rfl (List.append_assoc H [b] J) (List.append_assoc H' [b] J') (heq_otensor_assoc _ _ _)
          (heq_ocast _ _ _)).trans ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) hbg, ocomp_oid_right]
  unfold passStep
  rw [← ocomp_assoc, e1, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hfb (obimod_oid laws J'), hpf,
      ocomp_oid_left laws g hg.1, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hp hg, ocomp_oid_right]

/-- The cabling of two passages is congruent in the passages. -/
theorem heq_passStep {H H' J J' : List (Fin R.letters)} {b : Fin R.letters} (hH : H = H') (hJ : J = J')
    {p : R.OMap (H ++ [b]) ([b] ++ H)} {p' : R.OMap (H' ++ [b]) ([b] ++ H')} {q : R.OMap (J ++ [b]) ([b] ++ J)}
    {q' : R.OMap (J' ++ [b]) ([b] ++ J')} (hp : HEq p p') (hq : HEq q q') :
    HEq (passStep laws p q) (passStep laws p' q') := by
  subst hH hJ
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

/-- **A whiskered map in a whiskered context is whiskered by the joined words.** -/
theorem heq_whisker (L₁ L₂ R₁ R₂ : List (Fin R.letters)) {X Y : List (Fin R.letters)} (f : R.OMap X Y) :
    HEq (otensor laws (oid laws L₁)
        (otensor laws (otensor laws (oid laws L₂) (otensor laws f (oid laws R₂))) (oid laws R₁)))
      (otensor laws (oid laws (L₁ ++ L₂)) (otensor laws f (oid laws (R₂ ++ R₁)))) := by
  refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
      ((heq_otensor_assoc _ _ _).trans
        (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
          ((heq_otensor_assoc _ _ _).trans
            (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))))))).trans ?_
  exact (heq_otensor_assoc _ _ _).symm.trans
    (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl)

variable (laws) in
/-- **The composition of the bent endomorphisms of a path**: the nested cap of the path between the two bent words,
`1_U ⊗ cap_U ⊗ 1_{U^∨}`. -/
def nestMul {p : ℕ} (base : Fin p → Fin R.letters) (U : List (Fin p)) :
    R.OMap (R.nflat base U ++ R.nflat base U) (R.nflat base U) :=
  ocast R (by simp [nflat]) (by simp [nflat]) (otensor laws (oid laws (U.map base))
    (otensor laws (capWord laws (U.map base)) (oid laws (R.revDual (U.map base)))))

/-- **The composition of the bent endomorphisms of a path from its first piece**: the cap of the first letter between
the two bent words, then the composition for the rest of the path. -/
theorem heq_nestMul_cons {p : ℕ} (base : Fin p → Fin R.letters) (a : Fin p) (U : List (Fin p)) :
    HEq (nestMul laws base (a :: U))
      (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (nestMul laws base U) (oid laws [R.dual (base a)])))
        (ocast R (u' := ([base a] ++ R.nflat base U) ++
            ([R.dual (base a), base a] ++ (R.nflat base U ++ [R.dual (base a)])))
          (v' := [base a] ++ ((R.nflat base U ++ R.nflat base U) ++ [R.dual (base a)])) rfl (by simp)
          (otensor laws (oid laws ([base a] ++ R.nflat base U))
            (otensor laws (ocap laws (base a)) (oid laws (R.nflat base U ++ [R.dual (base a)])))))) := by
  have hcw := obimod_capWord laws (U.map base)
  have hY : R.OBimod laws (ocast R (u := R.revDual (U.map base) ++ ([R.dual (base a), base a] ++ U.map base))
        (u' := R.revDual ((a :: U).map base) ++ (a :: U).map base) (by simp [revDual_cons]) rfl
        (otensor laws (oid laws (R.revDual (U.map base))) (otensor laws (ocap laws (base a)) (oid laws (U.map base)))))
      := obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _)))
  have hcY : R.OBimod laws (otensor laws (capWord laws (U.map base)) (oid laws (R.revDual ((a :: U).map base)))) :=
      obimod_otensor hcw (obimod_oid laws _)
  unfold nestMul
  refine (heq_ocast _ _ _).trans ?_
  show HEq (otensor laws (oid laws ((a :: U).map base))
      (otensor laws (ocomp laws (capWord laws (U.map base))
          (ocast R (u := R.revDual (U.map base) ++ ([R.dual (base a), base a] ++ U.map base))
            (u' := R.revDual ((a :: U).map base) ++ (a :: U).map base) (by simp [revDual_cons]) rfl
            (otensor laws (oid laws (R.revDual (U.map base)))
              (otensor laws (ocap laws (base a)) (oid laws (U.map base))))))
        (oid laws (R.revDual ((a :: U).map base))))) _
  rw [WholeLifts.otensor_ocomp_oid _ _ _ hY, WholeLifts.otensor_oid_ocomp _ _ _ hcY]
  refine heq_ocomp (by simp [nflat, revDual_cons]) (by simp [nflat, revDual_cons]) (by simp [nflat, revDual_cons]) ?_ ?_
  · refine HEq.trans ?_ (heq_otensor rfl rfl (by simp [nflat]) (by simp [nflat]) HEq.rfl
        (heq_otensor (by simp [nflat]) (by simp [nflat]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl))
    refine HEq.trans ?_ (heq_whisker [base a] (U.map base) [R.dual (base a)] (R.revDual (U.map base)) _).symm
    exact heq_otensor (by simp) (by simp) (by simp [revDual_cons]) (by simp [revDual_cons]) (heq_oid (by simp))
      (heq_otensor rfl rfl (by simp [revDual_cons]) (by simp [revDual_cons]) HEq.rfl (heq_oid (by simp [revDual_cons])))
  · refine (heq_otensor rfl rfl (by simp [revDual_cons]) (by simp [revDual_cons]) HEq.rfl
        (heq_otensor (by simp [revDual_cons]) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans ?_
    refine (heq_whisker ((a :: U).map base) (R.revDual (U.map base)) (R.revDual ((a :: U).map base)) (U.map base)
        _).trans ?_
    exact (heq_otensor (by simp [nflat]) (by simp [nflat]) (by simp [nflat, revDual_cons])
        (by simp [nflat, revDual_cons]) (heq_oid (by simp [nflat]))
        (heq_otensor rfl rfl (by simp [nflat, revDual_cons]) (by simp [nflat, revDual_cons]) HEq.rfl
          (heq_oid (by simp [nflat, revDual_cons])))).trans (heq_ocast _ _ _).symm

/-- **The cap between two maps into joined words with a dual letter at the end and a letter at the start** passes the
second map: capping the last letter of the first map against the first letter of the second is the second map after
the cap of the first map against the letter. -/
theorem heq_capTensor_core {A N : List (Fin R.letters)} {c : Fin R.letters}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (oid laws ([c] ++ N)) (otensor laws (ocap laws c) (oid laws (N ++ [R.dual c]))))
        (ocast R (u' := ([c] ++ ([R.dual c] ++ A)) ++ ([c] ++ ([R.dual c] ++ A)))
          (v' := ([c] ++ N) ++ ([R.dual c, c] ++ (N ++ [R.dual c]))) rfl (by simp)
          (otensor laws (otensor laws (oid laws [c]) T) (otensor laws (oid laws [c]) T))))
      (otensor laws (oid laws [c])
        (ocomp laws (otensor laws (oid laws N) T)
          (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl (by simp)
            (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                  (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A)))))) := by
  have hcap : R.OBimod laws (ocap laws c) := obimod_ocap laws c
  have hNT : R.OBimod laws (otensor laws (oid laws N) T) := obimod_otensor (obimod_oid laws _) hT
  have hT1 : R.OBimod laws (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
        (otensor laws T (oid laws [c]))) := obimod_ocast _ _ (obimod_otensor hT (obimod_oid laws _))
  have hB : R.OBimod laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
          (otensor laws T (oid laws [c])))) := obimod_ocomp (obimod_otensor (obimod_oid laws _) hcap) hT1
  -- both sides are `1_c ⊗ (B ⊗ T)`, `B` the cap of `T` against the letter
  have eR : ocomp laws (otensor laws (oid laws N) T)
        (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl (by simp)
          (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
              (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A)))) =
      ocast R rfl (by simp)
        (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
            (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
              (otensor laws T (oid laws [c])))) T) := by
    apply eq_of_heq
    have eBT : otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
            (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
              (otensor laws T (oid laws [c])))) T =
        ocomp laws (otensor laws (oid laws (N ++ [])) T)
          (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
              (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hB hT, ocomp_oid_left laws _ hB.1, ocomp_oid_right]
    refine HEq.trans ?_ ((heq_ocast _ _ _).trans (heq_of_eq eBT)).symm
    exact heq_ocomp rfl (by simp) (by simp) (heq_otensor (by simp) (by simp) rfl rfl (heq_oid (by simp)) HEq.rfl)
      (heq_ocast _ _ _)
  have e3 : HEq (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws (N ++ [R.dual c]))))
        (ocast R (u' := ([R.dual c] ++ A) ++ ([c] ++ ([R.dual c] ++ A)))
          (v' := N ++ ([R.dual c, c] ++ (N ++ [R.dual c]))) rfl (by simp)
          (otensor laws T (otensor laws (oid laws [c]) T))))
      (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
          (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
            (otensor laws T (oid laws [c])))) T) := by
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm
        ((heq_ocast _ _ _).trans
          ((heq_otensor_assoc _ _ _).symm.trans
            (heq_otensor rfl (by simp) rfl rfl
              (heq_ocast (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp) _).symm
              HEq.rfl)))).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hT1 (obimod_oid laws _), ocomp_oid_left laws _ hT.1]
  have hK' : R.OBimod laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws (N ++ [R.dual c])))) :=
      obimod_otensor (obimod_oid laws _) (obimod_otensor hcap (obimod_oid laws _))
  rw [eR]
  refine HEq.trans ?_ (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _).symm)
  refine (heq_ocomp (by simp) (by simp) (by simp)
      ((heq_otensor rfl rfl rfl rfl (WholeLifts.heq_oid_append [c] N) HEq.rfl).trans (heq_otensor_assoc _ _ _))
      ((heq_ocast _ _ _).trans
        ((heq_otensor_assoc _ _ _).trans
          (heq_otensor rfl rfl rfl (by simp) HEq.rfl
            (heq_ocast (u' := ([R.dual c] ++ A) ++ ([c] ++ ([R.dual c] ++ A)))
              (v' := N ++ ([R.dual c, c] ++ (N ++ [R.dual c]))) rfl (by simp) _).symm)))).trans ?_
  rw [← WholeLifts.otensor_oid_ocomp _ _ _ hK']
  exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl e3

/-- **The cap of a map against the letter of a chart**: capping the dual letter at the end of a map against the
letter of a chart beside it is the cap of the map against the letter, beside the dual letter, after the chart. -/
theorem heq_capChart {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
            (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
              (otensor laws T (oid laws [c])))) (oid laws [R.dual c]))
        (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := (([R.dual c] ++ A) ++ [c]) ++ [R.dual c]) rfl (by simp)
          (otensor laws (oid laws ([R.dual c] ++ A)) χ)))
      (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws [R.dual c])))
        (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := N ++ ([R.dual c, c] ++ [R.dual c])) rfl (by simp)
          (otensor laws T χ))) := by
  have hT1 : R.OBimod laws (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
        (otensor laws T (oid laws [c]))) := obimod_ocast _ _ (obimod_otensor hT (obimod_oid laws _))
  rw [WholeLifts.otensor_ocomp_oid _ _ _ hT1, ← ocomp_assoc]
  refine heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _) ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine (heq_ocomp rfl (by simp) (by simp)
      ((heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans
          (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [c] [R.dual c])))))
      (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right]
  exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_oid_left laws χ hχ.1))

/-- **The cap of a map against a chart beside a word**: the cap of the dual letter at the end of a map against
the letter of a chart beside a word, beside the rest, is the cap of the map against the chart beside the word. -/
theorem heq_capChart_whisker {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl
          (by simp)
          (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
              (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))))
        (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) rfl
          (by simp)
          (otensor laws (oid laws ([R.dual c] ++ A))
            (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))))
      (otensor laws (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws [R.dual c])))
          (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := N ++ ([R.dual c, c] ++ [R.dual c])) rfl (by simp)
            (otensor laws T χ))) (oid laws A)) := by
  have e : otensor laws (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
              (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                (otensor laws T (oid laws [c])))) (oid laws [R.dual c]))
          (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := (([R.dual c] ++ A) ++ [c]) ++ [R.dual c]) rfl (by simp)
            (otensor laws (oid laws ([R.dual c] ++ A)) χ))) (oid laws A) =
      ocomp laws (otensor laws (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
              (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                (otensor laws T (oid laws [c])))) (oid laws [R.dual c])) (oid laws A))
        (otensor laws (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := (([R.dual c] ++ A) ++ [c]) ++ [R.dual c]) rfl
            (by simp) (otensor laws (oid laws ([R.dual c] ++ A)) χ)) (oid laws A)) := WholeLifts.otensor_ocomp_oid _ _ _
        (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hχ))
  refine HEq.trans ?_ (heq_otensor rfl (by simp) rfl rfl (heq_capChart hχ hT) HEq.rfl)
  rw [e]
  refine heq_ocomp (by simp) (by simp) (by simp)
    ((heq_ocast _ _ _).trans
      ((heq_otensor rfl rfl rfl rfl HEq.rfl (WholeLifts.heq_oid_append _ _)).trans (heq_otensor_assoc _ _ _).symm)) ?_
  exact (heq_ocast _ _ _).trans
    ((heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans
      ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))

/-- The cap between two maps of the form `(1 ⊗ T)(P ⊗ 1)`, after the cap passes the second `T`. -/
theorem heq_capTensor_left {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (oid laws ([c] ++ N)) (otensor laws (ocap laws c) (oid laws (N ++ [R.dual c]))))
        (ocast R (u' := (At ++ A) ++ (At ++ A)) (v' := ([c] ++ N) ++ ([R.dual c, c] ++ (N ++ [R.dual c]))) rfl (by simp)
          (otensor laws (ocomp laws (otensor laws (oid laws [c]) T)
              (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))
            (ocomp laws (otensor laws (oid laws [c]) T)
              (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))))))
      (ocomp laws (otensor laws (oid laws [c])
          (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl
              (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                  (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                    (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))))))
        (ocast R (u' := (At ++ A) ++ (At ++ A)) (v' := [c] ++ ((([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A))) rfl
          (by simp)
          (otensor laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))
            (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))))) := by
  have hX : R.OBimod laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))) :=
      obimod_ocast _ _ (obimod_otensor hχ (obimod_oid laws _))
  have hTc : R.OBimod laws (otensor laws (oid laws [c]) T) := obimod_otensor (obimod_oid laws _) hT
  have e1 : otensor laws (ocomp laws (otensor laws (oid laws [c]) T)
          (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))
        (ocomp laws (otensor laws (oid laws [c]) T)
          (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))) =
      ocomp laws (otensor laws (otensor laws (oid laws [c]) T) (otensor laws (oid laws [c]) T))
        (otensor laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))
          (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))) :=
        (otensor_ocomp_obimod laws _ _ _ _ hX hTc).symm
  rw [e1, ← ocomp_ocast_rfl_left, ocomp_assoc]
  exact heq_ocomp rfl (by simp) (by simp) (heq_capTensor_core hT) (heq_ocast _ _ _).symm

/-- The second chart beside the first letter is the first letter beside the second chart. -/
theorem heq_capTensor_innerA {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (oid laws [c])
          (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl
              (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                  (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                    (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))))))
        (ocast R (u' := ([c] ++ ([R.dual c] ++ A)) ++ (At ++ A))
          (v' := [c] ++ ((([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A))) rfl (by simp)
          (otensor laws (oid laws ([c] ++ ([R.dual c] ++ A)))
            (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))))
      (otensor laws (oid laws [c])
        (ocomp laws (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl
              (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                  (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                    (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A)))))
          (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) rfl
            (by simp)
            (otensor laws (oid laws ([R.dual c] ++ A))
              (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))))) := by
  have hT1 : R.OBimod laws (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
        (otensor laws T (oid laws [c]))) := obimod_ocast _ _ (obimod_otensor hT (obimod_oid laws _))
  have hB : R.OBimod laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
          (otensor laws T (oid laws [c])))) := obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_ocap laws _))
      hT1
  have hY : R.OBimod laws (ocomp laws (otensor laws (oid laws N) T)
        (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl (by simp)
          (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
              (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))))) := obimod_ocomp
      (obimod_otensor (obimod_oid laws _) hT) (obimod_ocast _ _ (obimod_otensor hB (obimod_oid laws _)))
  rw [WholeLifts.otensor_oid_ocomp _ _ _ hY]
  exact heq_ocomp (by simp) rfl rfl HEq.rfl
    ((heq_ocast _ _ _).trans
      ((heq_otensor rfl rfl rfl rfl (WholeLifts.heq_oid_append _ _) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _).symm))))

/-- The cap of the first `T` against the second chart. -/
theorem heq_capTensor_innerB {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (ocomp laws (otensor laws (oid laws N) T)
          (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl (by simp)
            (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                  (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A)))))
        (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) rfl
          (by simp)
          (otensor laws (oid laws ([R.dual c] ++ A))
            (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))))
      (ocomp laws (otensor laws (oid laws N) T)
        (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := N ++ ([R.dual c] ++ A)) (by simp) (by simp)
          (otensor laws (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws [R.dual c])))
              (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := N ++ ([R.dual c, c] ++ [R.dual c])) rfl (by simp)
                (otensor laws T χ))) (oid laws A)))) :=
  (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans
    (heq_ocomp rfl (by simp) rfl HEq.rfl ((heq_capChart_whisker hχ hT).trans (heq_ocast _ _ _).symm))

/-- The cap of the first `T` against the second chart, beside the first letter. -/
theorem heq_capTensor_inner {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (oid laws [c])
          (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl
              (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                  (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                    (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))))))
        (ocast R (u' := ([c] ++ ([R.dual c] ++ A)) ++ (At ++ A))
          (v' := [c] ++ ((([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A))) rfl (by simp)
          (otensor laws (oid laws ([c] ++ ([R.dual c] ++ A)))
            (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))))
      (otensor laws (oid laws [c])
        (ocomp laws (otensor laws (oid laws N) T)
          (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := N ++ ([R.dual c] ++ A)) (by simp) (by simp)
            (otensor laws (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws [R.dual c])))
                (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := N ++ ([R.dual c, c] ++ [R.dual c])) rfl (by simp)
                  (otensor laws T χ))) (oid laws A))))) :=
  (heq_capTensor_innerA hT).trans (heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_capTensor_innerB hχ hT))

/-- The cap between two maps of the form `(1 ⊗ T)(P ⊗ 1)`, after the cap passes the second chart. -/
theorem heq_capTensor_right {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (oid laws [c])
          (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := (([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A)) (v' := N ++ ([R.dual c] ++ A)) rfl
              (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (ocap laws c))
                  (ocast R (u' := ([R.dual c] ++ A) ++ [c]) (v' := N ++ [R.dual c, c]) rfl (by simp)
                    (otensor laws T (oid laws [c])))) (oid laws ([R.dual c] ++ A))))))
        (ocast R (u' := (At ++ A) ++ (At ++ A)) (v' := [c] ++ ((([R.dual c] ++ A) ++ [c]) ++ ([R.dual c] ++ A))) rfl
          (by simp)
          (otensor laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))
            (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))))
      (ocomp laws (otensor laws (oid laws [c])
          (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := N ++ ([R.dual c] ++ A)) (by simp) (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws [R.dual c])))
                  (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := N ++ ([R.dual c, c] ++ [R.dual c])) rfl (by simp)
                    (otensor laws T χ))) (oid laws A)))))
        (ocast R (u' := (At ++ A) ++ (At ++ A)) (v' := [c] ++ (([R.dual c] ++ A) ++ (At ++ A))) (by simp) (by simp)
          (otensor laws χ (oid laws (A ++ (At ++ A)))))) := by
  have hX : R.OBimod laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))) :=
      obimod_ocast _ _ (obimod_otensor hχ (obimod_oid laws _))
  have eXX : otensor laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))
        (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))) =
      ocomp laws (otensor laws (oid laws ([c] ++ ([R.dual c] ++ A)))
          (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))
        (otensor laws (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))
          (oid laws (At ++ A))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hX hX, ocomp_oid_left laws _ hX.1, ocomp_oid_right]
  rw [eXX, ← ocomp_ocast_rfl_left, ocomp_assoc]
  exact heq_ocomp rfl (by simp) rfl (heq_capTensor_inner hχ hT)
    ((heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      ((heq_otensor_assoc _ _ _).trans
        ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))).trans
          (heq_ocast _ _ _).symm)))

/-- **The cap between two maps of the form `(1 ⊗ T)(P ⊗ 1)`**: capping the last letter of the first against the
first letter of the second is the second `T` after the cap of the first `T` against the chart of the second, behind
the first chart. -/
theorem heq_capTensor {At A N : List (Fin R.letters)} {c : Fin R.letters} {χ : R.OMap At [c, R.dual c]}
    {T : R.OMap ([R.dual c] ++ A) (N ++ [R.dual c])} (hχ : R.OBimod laws χ) (hT : R.OBimod laws T) :
    HEq (ocomp laws (otensor laws (oid laws ([c] ++ N)) (otensor laws (ocap laws c) (oid laws (N ++ [R.dual c]))))
        (ocast R (u' := (At ++ A) ++ (At ++ A)) (v' := ([c] ++ N) ++ ([R.dual c, c] ++ (N ++ [R.dual c]))) rfl (by simp)
          (otensor laws (ocomp laws (otensor laws (oid laws [c]) T)
              (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A))))
            (ocomp laws (otensor laws (oid laws [c]) T)
              (ocast R rfl (List.append_assoc [c] [R.dual c] A) (otensor laws χ (oid laws A)))))))
      (ocomp laws (otensor laws (oid laws [c])
          (ocomp laws (otensor laws (oid laws N) T)
            (ocast R (u' := ([R.dual c] ++ A) ++ (At ++ A)) (v' := N ++ ([R.dual c] ++ A)) (by simp) (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws N) (otensor laws (ocap laws c) (oid laws [R.dual c])))
                  (ocast R (u' := ([R.dual c] ++ A) ++ At) (v' := N ++ ([R.dual c, c] ++ [R.dual c])) rfl (by simp)
                    (otensor laws T χ))) (oid laws A)))))
        (ocast R (u' := (At ++ A) ++ (At ++ A)) (v' := [c] ++ (([R.dual c] ++ A) ++ (At ++ A))) (by simp) (by simp)
          (otensor laws χ (oid laws (A ++ (At ++ A)))))) :=
  (heq_capTensor_left hχ hT).trans (heq_capTensor_right hχ hT)

/-! ### The bent composition of two states of a nested word -/

section BendNest

variable (laws) in
/-- The empty word is a unit on the left. -/
theorem heq_oid_nil_otensor {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    HEq (otensor laws (oid laws []) f) f :=
  heq_of_eq (oid_nil_otensor laws f hf)

variable (laws) in
/-- The empty word is a unit on the right. -/
theorem heq_otensor_oid_nil {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    HEq (otensor laws f (oid laws [])) f :=
  (heq_of_eq (otensor_oid_nil laws f hf)).trans (heq_ocast _ _ _)

/-- **A state beside the target of a map, after the map**, is the state beside the map. -/
theorem heq_state_ocomp {A B B' : List (Fin R.letters)} (n : R.OMap [] A) (X : R.OMap B B') (hX : R.LeftLinear X) :
    HEq (ocomp laws (otensor laws n (oid laws B')) X) (otensor laws n X) := by
  have e : ocomp laws (otensor laws n (oid laws B')) (otensor laws (oid laws []) X) = otensor laws n X := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (obimod_oid laws B'), ocomp_oid_right,
        ocomp_oid_left laws X hX]
  exact (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_oid_nil_otensor laws X hX).symm).trans (heq_of_eq e)

variable (T : List (Fin R.letters))

/-- **Capping the first of two nested words first** gives the two caps side by side. -/
theorem capWord_capWord_left :
    HEq (ocomp laws (capWord laws T)
        (ocast R rfl (List.nil_append _) (otensor laws (capWord laws T) (oid laws (R.revDual T ++ T)))))
      (otensor laws (capWord laws T) (capWord laws T)) := by
  have hC := obimod_capWord laws T
  refine (heq_ocomp rfl (by simp) (by simp) (heq_oid_nil_otensor laws _ hC.1).symm (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hC hC, ocomp_oid_left laws _ hC.1, ocomp_oid_right]

/-- **Capping the second of two nested words first** gives the two caps side by side. -/
theorem capWord_capWord_right :
    HEq (ocomp laws (capWord laws T)
        (ocast R rfl (List.append_nil _) (otensor laws (oid laws (R.revDual T ++ T)) (capWord laws T))))
      (otensor laws (capWord laws T) (capWord laws T)) := by
  have hC := obimod_capWord laws T
  refine (heq_ocomp rfl (by simp) (by simp) (heq_otensor_oid_nil laws _ hC.1).symm (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hC.1]

/-- **The cap of a word after the cap of the two middle words** is the two caps side by side, behind the word. -/
theorem capWord_nest_left :
    HEq (ocomp laws (ocast R (u' := (T ++ R.revDual T) ++ T) (v' := T ++ []) (by simp) rfl
          (otensor laws (oid laws T) (capWord laws T)))
        (otensor laws (ocast R (u' := (T ++ R.revDual T) ++ (T ++ R.revDual T)) (v' := T ++ R.revDual T) (by simp)
            (by simp) (otensor laws (oid laws T) (otensor laws (capWord laws T) (oid laws (R.revDual T)))))
          (oid laws T))) (otensor laws (oid laws T) (otensor laws (capWord laws T) (capWord laws T))) := by
  have hC := obimod_capWord laws T
  have e : HEq (otensor laws (ocast R (u' := (T ++ R.revDual T) ++ (T ++ R.revDual T)) (v' := T ++ R.revDual T)
          (by simp) (by simp) (otensor laws (oid laws T) (otensor laws (capWord laws T) (oid laws (R.revDual T)))))
        (oid laws T))
      (otensor laws (oid laws T)
        (ocast R rfl (List.nil_append _) (otensor laws (capWord laws T) (oid laws (R.revDual T ++ T))))) := by
    refine (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))).trans ?_
    exact (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _) e).trans ?_
  rw [← oid_otensor_ocomp _ _ hC]
  exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (capWord_capWord_left T)

/-- **The cap of a word after the cap of the last two words** is the two caps side by side, behind the word. -/
theorem capWord_nest_right :
    HEq (ocomp laws (ocast R (u' := (T ++ R.revDual T) ++ T) (v' := T ++ []) (by simp) rfl
          (otensor laws (oid laws T) (capWord laws T)))
        (ocast R (u' := ((T ++ R.revDual T) ++ (T ++ R.revDual T)) ++ T) (v' := (T ++ R.revDual T) ++ T) (by simp)
          (by simp)
          (otensor laws (oid laws (T ++ R.revDual T))
            (ocast R (u' := (T ++ R.revDual T) ++ T) (v' := T ++ []) (by simp) rfl
              (otensor laws (oid laws T) (capWord laws T))))))
      (otensor laws (oid laws T) (otensor laws (capWord laws T) (capWord laws T))) := by
  have hC := obimod_capWord laws T
  have e : HEq (ocast R (u' := ((T ++ R.revDual T) ++ (T ++ R.revDual T)) ++ T) (v' := (T ++ R.revDual T) ++ T)
        (by simp) (by simp)
        (otensor laws (oid laws (T ++ R.revDual T))
          (ocast R (u' := (T ++ R.revDual T) ++ T) (v' := T ++ []) (by simp) rfl
            (otensor laws (oid laws T) (capWord laws T)))))
      (otensor laws (oid laws T)
        (ocast R rfl (List.append_nil _) (otensor laws (oid laws (R.revDual T ++ T)) (capWord laws T)))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws T (R.revDual T)).symm) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl).trans ?_
    exact (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _) e).trans ?_
  rw [← oid_otensor_ocomp _ _ hC]
  exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (capWord_capWord_right T)

/-- The bend of the nested product of two states, as the bend of the first state beside the bend of the second, for a
left-linear, right-linear first state and a right-linear second state. -/
theorem bendMap_nest_left_of_olin {n₁ n₂ : R.OMap [] (T ++ R.revDual T)}
    (h₁ : R.LeftLinear n₁ ∧ R.OLin laws n₁) (h₂ : R.OLin laws n₂) :
    HEq (bendMap laws T (ocomp laws (ocast R (u' := (T ++ R.revDual T) ++ (T ++ R.revDual T)) (v' := T ++ R.revDual T)
            (by simp) (by simp) (otensor laws (oid laws T) (otensor laws (capWord laws T) (oid laws (R.revDual T)))))
          (otensor laws n₁ n₂)))
      (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R (u' := [] ++ T) (v' := T ++ (R.revDual T ++ T)) rfl (by simp)
          (otensor laws n₁ (bendMap laws T n₂)))) := by
  have hC := obimod_capWord laws T
  have hN : R.OLin laws (otensor laws n₁ n₂) := olin_otensor h₁.2 h₂
  have hG : R.OBimod laws (ocast R (u' := (T ++ R.revDual T) ++ T) (v' := T ++ []) (by simp) rfl
        (otensor laws (oid laws T) (capWord laws T))) := obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hC)
  unfold bendMap
  refine (heq_ocomp (by simp) (by simp) rfl
      (heq_ocast (u' := (T ++ R.revDual T) ++ T) (v' := T ++ []) (by simp) rfl _).symm
      ((heq_ocast _ _ _).trans (heq_of_eq (tensor_post _ _ hN T)))).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp rfl rfl rfl ((capWord_nest_left T).trans (capWord_nest_right T).symm) HEq.rfl).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _) ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) (heq_otensor_assoc _ _ _)).trans ?_
  rw [otensor_ocomp laws _ _ _ _ h₁.2 hG.2.1, ocomp_oid_left laws _ h₁.1]
  exact heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) (heq_ocast _ _ _).symm)

/-- The composition of the bends of two states, as the bend of the first state beside the bend of the second. -/
theorem bendMap_nest_right_of_any (n₁ n₂ : R.OMap [] (T ++ R.revDual T)) :
    HEq (ocomp laws (bendMap laws T n₁) (ocast R rfl (List.append_nil T) (bendMap laws T n₂)))
      (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R (u' := [] ++ T) (v' := T ++ (R.revDual T ++ T)) rfl (by simp)
          (otensor laws n₁ (bendMap laws T n₂)))) := by
  have hZ : R.LeftLinear (ocast R rfl (List.append_nil T) (bendMap laws T n₂)) :=
    leftLinear_ocast _ _ (leftLinear_bendMap T n₂)
  rw [show bendMap laws T n₁ = ocomp laws (otensor laws (oid laws T) (capWord laws T))
      (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n₁ (oid laws T))) from rfl]
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine heq_ocomp (by simp) rfl rfl HEq.rfl ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine (heq_ocomp rfl (by simp) (by simp) (heq_ocast _ _ _) HEq.rfl).trans ?_
  refine (heq_state_ocomp n₁ _ hZ).trans ?_
  exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)

/-- **The bend of the nested product of two right-linear states is the composition of their bends** (for Lemma 15.23),
the first state also left-linear. -/
theorem bendMap_nest_of_olin {n₁ n₂ : R.OMap [] (T ++ R.revDual T)}
    (h₁ : R.LeftLinear n₁ ∧ R.OLin laws n₁) (h₂ : R.OLin laws n₂) :
    HEq (bendMap laws T (ocomp laws (ocast R (u' := (T ++ R.revDual T) ++ (T ++ R.revDual T)) (v' := T ++ R.revDual T)
            (by simp) (by simp) (otensor laws (oid laws T) (otensor laws (capWord laws T) (oid laws (R.revDual T)))))
          (otensor laws n₁ n₂)))
      (ocomp laws (bendMap laws T n₁) (ocast R rfl (List.append_nil T) (bendMap laws T n₂))) :=
  (bendMap_nest_left_of_olin T h₁ h₂).trans (bendMap_nest_right_of_any T n₁ n₂).symm

end BendNest

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-! ### The letters pass the neutral diagrams -/

section Letters

variable (W) in
/-- **A map of neutral words is natural for the passages of the letters**: `r_{c,U'} (f ⊗ 1_c) = (1_c ⊗ f) r_{c,U}`
for every letter `c`. -/
def LettersPass {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')) : Prop :=
  ∀ c : Fin R.letters, ocomp laws (W.passWord c U') (otensor laws f (oid laws [c])) =
    ocomp laws (otensor laws (oid laws [c]) f) (W.passWord c U)

/-- Naturality for the passages of the letters is kept along equal words. -/
theorem lettersPass_of_heq {U₁ U₁' U₂ U₂' : List W.T} (hU : U₁ = U₂) (hU' : U₁' = U₂')
    {f : R.OMap (W.wword U₁) (W.wword U₁')} {g : R.OMap (W.wword U₂) (W.wword U₂')} (h : HEq f g)
    (hf : W.LettersPass f) :
    W.LettersPass g := by
  subst hU hU'
  cases eq_of_heq h
  exact hf

/-- Naturality for the passages of the letters is kept by composition. -/
theorem lettersPass_ocomp {U V X : List W.T} {g : R.OMap (W.wword V) (W.wword X)} {f : R.OMap (W.wword U) (W.wword V)}
    (hg : R.OBimod laws g) (hf : R.OBimod laws f) (hgn : W.LettersPass g) (hfn : W.LettersPass f) :
    W.LettersPass (ocomp laws g f) := by
  intro c
  rw [otensor_ocomp_oid _ _ _ hf, ocomp_assoc, hgn c, ← ocomp_assoc, hfn c, ocomp_assoc, ← otensor_oid_ocomp _ _ _ hg]

variable (hW : W.Laws)
include hW

/-- The passage of a one-letter word of whole types is the passage of its type. -/
theorem heq_passWord_single (c : Fin R.letters) (t : W.T) :
    HEq (W.passWord c [t]) (W.pass t c) := by
  have hp := hW.obimod_pass t c
  refine (W.heq_passWord_cons c t []).trans ?_
  have e1 : HEq (ocast R (v' := (W.word t ++ [c]) ++ W.wword []) rfl (by simp)
        (otensor laws (oid laws (W.word t)) (W.passWord c []))) (oid laws ((W.word t ++ [c]) ++ W.wword [])) :=
      (heq_ocast _ _ _).trans
      ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (W.heq_passWord_nil c)).trans
        ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (by simp [wword]))))
  refine (heq_ocomp (by simp [wword]) rfl rfl HEq.rfl e1).trans ?_
  rw [ocomp_oid_right]
  show HEq (otensor laws (W.pass t c) (oid laws [])) (W.pass t c)
  rw [otensor_oid_nil laws _ hp.1]
  exact heq_ocast _ _ _

/-- The range projection of a word of whole types is natural for the passages of the letters. -/
theorem lettersPass_projWord (U : List W.T) :
    W.LettersPass (W.projWord U) := fun c => by
  rw [passWord_in hW c U, passWord_out hW c U]

/-- Naturality for the passages of the letters is kept by the tensor product, through the cabled passages. -/
theorem lettersPass_otensor {U U' V V' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    {g : R.OMap (W.wword V) (W.wword V')} (hf : R.OBimod laws f) (hg : R.OBimod laws g) (hfn : W.LettersPass f)
    (hgn : W.LettersPass g) :
    W.LettersPass (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g)) := by
  intro c
  have key := passStep_natural (p := W.passWord c U) (p' := W.passWord c U') (q := W.passWord c V)
      (q' := W.passWord c V') hf hg (obimod_passWord hW c U) (obimod_passWord hW c V') (hfn c) (hgn c)
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passWord_append hW c U' V')
      ((heq_otensor (W.wword_append U V) (W.wword_append U' V') rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        (heq_otensor_assoc _ _ _))).trans ((heq_of_eq key).trans ?_)
  exact HEq.symm (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      ((heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U' V') HEq.rfl (heq_ocast _ _ _)).trans
        (heq_otensor_assoc _ _ _).symm) (heq_passWord_append hW c U V))

/-- **The adjoint of a compressed map natural for the passages of the letters is natural for them.** -/
theorem lettersPass_oadj {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : R.OBimod laws f)
    (hf1 : ocomp laws f (W.projWord U) = f) (hf2 : ocomp laws (W.projWord U') f = f) (hfn : W.LettersPass f) :
    W.LettersPass (oadj laws f) := by
  intro c
  have hfa := obimod_oadj laws hf
  have h1 : ocomp laws (oadj laws f) (W.projWord U') = oadj laws f := by
    rw [← oadj_projWord hW U', ← oadj_ocomp, hf2]
  have h2 : ocomp laws (W.projWord U) (oadj laws f) = oadj laws f := by
    rw [← oadj_projWord hW U, ← oadj_ocomp, hf1]
  have hA : ocomp laws (otensor laws (oadj laws f) (oid laws [c])) (oadj laws (W.passWord c U')) =
      ocomp laws (oadj laws (W.passWord c U)) (otensor laws (oid laws [c]) (oadj laws f)) := by
    have h := congrArg (oadj laws) (hfn c)
    rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hf.2.2 (leftComm_oid laws _),
        oadj_otensor laws _ _ (olin_oid _) hf.2.1, oadj_oid] at h
    exact h
  calc ocomp laws (W.passWord c U) (otensor laws (oadj laws f) (oid laws [c]))
      = ocomp laws (W.passWord c U) (ocomp laws (otensor laws (oadj laws f) (oid laws [c]))
          (ocomp laws (oadj laws (W.passWord c U')) (W.passWord c U'))) := by
        rw [passWord_isom hW c U', ← otensor_ocomp_oid _ _ _ (obimod_projWord hW U'), h1]
    _ = ocomp laws (ocomp laws (W.passWord c U) (oadj laws (W.passWord c U)))
          (ocomp laws (otensor laws (oid laws [c]) (oadj laws f)) (W.passWord c U')) := by
        rw [ocomp_assoc laws (otensor laws (oadj laws f) (oid laws [c])), hA]
        simp only [ocomp_assoc]
    _ = ocomp laws (otensor laws (oid laws [c]) (oadj laws f)) (W.passWord c U') := by
        rw [passWord_coisom hW c U, ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_projWord hW U), h2]

/-- The product of a whole type is natural for the passages of the letters. -/
theorem lettersPass_mul (t : W.T) :
    W.LettersPass (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) := by
  intro c
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passWord_single hW c t)
      (heq_otensor (wword_pair t t) (wword_single t) rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans ?_
  rw [hW.pass_mul]
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    (heq_otensor rfl rfl (wword_pair t t).symm (wword_single t).symm HEq.rfl (heq_ocast _ _ _).symm) (heq_ocast _ _ _)

/-- The unit of a whole type is natural for the passages of the letters. -/
theorem lettersPass_unit (t : W.T) :
    W.LettersPass (ocast R (u' := W.wword []) rfl (wword_single t).symm (W.unit t)) := by
  intro c
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_passWord_single hW c t)
      (heq_otensor rfl (wword_single t) rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans ?_
  refine (heq_of_eq (hW.pass_unit t c)).trans ((heq_ocast _ _ _).trans ?_)
  refine HEq.symm ((heq_ocomp rfl rfl (by simp [wword]) HEq.rfl (W.heq_passWord_nil c)).trans
      ((heq_of_eq (ocomp_oid_right laws _)).trans ?_))
  exact heq_otensor rfl rfl rfl (wword_single t) HEq.rfl (heq_ocast _ _ _)

/-- **The passage of a whole type through the word of another commutes with the passages of a letter**: the passage
of `t` through the word of `t'`, after the passage of a letter through `t t'`, is the passage of the letter through
`t' t` after the passage of `t` through the word of `t'`. -/
theorem passStep_passPhys (t t' : W.T) (d : Fin R.letters) :
    HEq (ocomp laws (otensor laws (oid laws [d]) (W.passPhys t (W.word t')))
        (passStep laws (H := W.word t) (J := W.word t') (W.pass t d) (W.pass t' d)))
      (ocomp laws (passStep laws (H := W.word t') (J := W.word t) (W.pass t' d) (W.pass t d))
          (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.passPhys t (W.word t')) (oid laws [d])))) := by
  have hA : HEq (ocomp laws (otensor laws (oid laws [d]) (W.passPhys t (W.word t')))
        (passStep laws (H := W.word t) (J := W.word t') (W.pass t d) (W.pass t' d)))
      (ocomp laws (W.passPhys t ([d] ++ W.word t')) (otensor laws (oid laws (W.word t)) (W.pass t' d))) := by
    unfold passStep
    exact (heq_of_eq (ocomp_assoc laws _ _ _)).trans
      (heq_ocomp rfl (by simp) rfl
        ((heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _).symm).trans (W.heq_passPhys_cons t d (W.word t')).symm)
        (heq_ocast _ _ _))
  have hC : HEq (ocomp laws (otensor laws (W.pass t' d) (oid laws (W.word t))) (W.passPhys t (W.word t' ++ [d])))
      (ocomp laws (passStep laws (H := W.word t') (J := W.word t) (W.pass t' d) (W.pass t d))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.passPhys t (W.word t')) (oid laws [d])))) := by
    unfold passStep
    refine HEq.trans ?_ (heq_of_eq (ocomp_assoc laws _ _ _))
    refine heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_passPhys_append hW t (W.word t') [d]).trans ?_)
    exact heq_ocomp (by simp) rfl (by simp)
      ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_passPhys_single hW t d)).trans (heq_ocast _ _ _).symm)
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
  exact hA.trans ((heq_of_eq (hW.pass_natural_pass t t' d)).trans hC)

/-- The crossing of two whole types is natural for the passages of the letters. -/
theorem lettersPass_cross (t t' : W.T) :
    W.LettersPass (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) := by
  intro d
  have hpp := obimod_passPhys hW t (W.word t')
  have hPP : R.OBimod laws (otensor laws (W.proj t) (W.proj t')) := obimod_otensor (hW.obimod_proj t)
      (hW.obimod_proj t')
  have hP : ∀ s s' : W.T, HEq (W.passWord d [s, s'])
      (passStep laws (H := W.word s) (J := W.word s') (W.pass s d) (W.pass s' d)) := fun s s' =>
    (heq_passWord_append hW d [s] [s']).trans
      (heq_passStep (wword_single s) (wword_single s') (heq_passWord_single hW d s) (heq_passWord_single hW d s'))
  have eIn := passStep_in (W.pass t d) (W.pass t' d) (W.proj t) (W.proj t') (hW.obimod_pass t' d) (hW.obimod_proj t)
      (hW.pass_proj t d) (hW.pass_proj t' d)
  have eOut := passStep_out (W.pass t d) (W.pass t' d) (W.proj t) (W.proj t') (hW.obimod_pass t d) (hW.obimod_proj t')
      (pass_range hW t d) (pass_range hW t' d)
  -- the passage of the letter through `t' t` after the crossing
  have hL : HEq (ocomp laws (W.passWord d [t', t])
        (otensor laws (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) (oid laws [d])))
      (ocomp laws (otensor laws (oid laws [d]) (W.passPhys t (W.word t')))
        (passStep laws (H := W.word t) (J := W.word t') (W.pass t d) (W.pass t' d))) := by
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (hP t' t)
        ((heq_otensor (wword_pair t t') (wword_pair t' t) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
          (heq_ocast (u' := (W.word t ++ W.word t') ++ [d]) rfl (List.append_assoc _ _ _) _).symm)).trans ?_
    rw [cross_eq_pass hW t t', otensor_ocomp_oid _ _ _ hPP, ← ocomp_ocast_rfl_left, ocomp_assoc]
    refine (heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) rfl (passStep_passPhys hW t t' d).symm
        (heq_otensor_assoc _ _ _)).trans ?_
    exact heq_of_eq ((ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws _) eIn))
  -- the crossing after the passage of the letter through `t t'`
  have hR : HEq (ocomp laws (otensor laws (oid laws [d])
          (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) (W.passWord d [t, t']))
      (ocomp laws (otensor laws (oid laws [d]) (W.passPhys t (W.word t')))
        (passStep laws (H := W.word t) (J := W.word t') (W.pass t d) (W.pass t' d))) := by
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_otensor rfl rfl (wword_pair t t') (wword_pair t' t) HEq.rfl (heq_ocast _ _ _)) (hP t t')).trans ?_
    rw [cross_eq_pass hW t t', otensor_oid_ocomp _ _ _ hpp]
    refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans (heq_ocomp rfl rfl rfl HEq.rfl ?_)
    exact (heq_ocomp rfl rfl rfl (heq_otensor_assoc _ _ _).symm HEq.rfl).trans (heq_of_eq eOut)
  exact eq_of_heq (hL.trans hR.symm)

variable {G : W.Gens}

/-- **The passages of the letters are natural for the uncut readings of the neutral diagrams**, if they are natural for
the further generators. -/
theorem lettersPass_phys (hG : G.Laws) (hgen : ∀ k, W.LettersPass (G.val k)) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V), W.LettersPass (d.phys R.unit)
  | _, _, .id U => by
    show W.LettersPass (ocut R R.unit (W.projWord (U.map G.ty)))
    rw [ocut_unit laws]
    exact lettersPass_projWord hW _
  | _, _, .mul a => by
    show W.LettersPass (ocut R R.unit (ocast R (wword_pair _ _).symm (wword_single _).symm (W.mul (G.ty a))))
    rw [ocut_unit laws]
    exact lettersPass_mul hW _
  | _, _, .unit a => by
    show W.LettersPass (U := [])
      (ocut R R.unit (ocast R (u' := W.wword []) rfl (wword_single _).symm (W.unit (G.ty a))))
    rw [ocut_unit laws]
    exact lettersPass_unit hW _
  | _, _, .symm a c => by
    show W.LettersPass (ocut R R.unit (ocast R (wword_pair _ _).symm (wword_pair _ _).symm (W.cross (G.ty a) (G.ty c))))
    rw [ocut_unit laws]
    exact lettersPass_cross hW _ _
  | _, _, .gen k => by
    show W.LettersPass (ocut R R.unit (G.val k))
    rw [ocut_unit laws]
    exact hgen k
  | _, _, .comp g f => lettersPass_ocomp (obimod_phys hW hG (isCentral_unit laws) g)
      (obimod_phys hW hG (isCentral_unit laws) f) (lettersPass_phys hG hgen g) (lettersPass_phys hG hgen f)
  | _, _, .tensor (U := U) (V := V) (U' := U') (V' := V') f g =>
      lettersPass_of_heq (List.map_append ..).symm (List.map_append ..).symm
        ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
        (lettersPass_otensor hW (obimod_phys hW hG (isCentral_unit laws) f) (obimod_phys hW hG (isCentral_unit laws) g)
          (lettersPass_phys hG hgen f) (lettersPass_phys hG hgen g))
  | _, _, .adj f => lettersPass_oadj hW (obimod_phys hW hG (isCentral_unit laws) f)
      (phys_proj hW hG (isCentral_unit laws) f).1 (phys_proj hW hG (isCentral_unit laws) f).2
      (lettersPass_phys hG hgen f)

/-- **The inverse passages of the letters are natural for a compressed map natural for the passages.** -/
theorem oadj_passWord_natural {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : R.OBimod laws f)
    (hf1 : ocomp laws f (W.projWord U) = f) (hf2 : ocomp laws (W.projWord U') f = f) (hfn : W.LettersPass f)
    (c : Fin R.letters) :
    ocomp laws (oadj laws (W.passWord c U')) (otensor laws (oid laws [c]) f) =
      ocomp laws (otensor laws f (oid laws [c])) (oadj laws (W.passWord c U)) := by
  symm
  calc ocomp laws (otensor laws f (oid laws [c])) (oadj laws (W.passWord c U))
      = ocomp laws (ocomp laws (otensor laws (W.projWord U') (oid laws [c])) (otensor laws f (oid laws [c])))
          (oadj laws (W.passWord c U)) := by
        rw [← otensor_ocomp_oid _ _ _ hf, hf2]
    _ = ocomp laws (oadj laws (W.passWord c U'))
          (ocomp laws (ocomp laws (W.passWord c U') (otensor laws f (oid laws [c]))) (oadj laws (W.passWord c U))) := by
        rw [← passWord_isom hW c U']
        simp only [ocomp_assoc]
    _ = ocomp laws (oadj laws (W.passWord c U'))
          (ocomp laws (otensor laws (oid laws [c]) f) (ocomp laws (W.passWord c U) (oadj laws (W.passWord c U)))) := by
        rw [hfn c]
        simp only [ocomp_assoc]
    _ = ocomp laws (oadj laws (W.passWord c U')) (otensor laws (oid laws [c]) f) := by
        rw [passWord_coisom hW c U, ← otensor_oid_ocomp _ _ _ hf, hf1]

variable {p : ℕ}

/-- **The inverse passage of a letter is natural for the product of the whole algebra of a word.** -/
theorem oadj_passWord_mulWord (ty : Fin p → W.T) (U : List (Fin p)) (c : Fin R.letters) :
    ocomp laws (oadj laws (W.passWord c (U.map ty))) (otensor laws (oid laws [c]) (W.mulWord (U.map ty))) =
      ocomp laws (otensor laws (W.mulWord (U.map ty)) (oid laws [c]))
        (ocast R (u' := [c] ++ (W.wword (U.map ty) ++ W.wword (U.map ty)))
          (v' := (W.wword (U.map ty) ++ W.wword (U.map ty)) ++ [c]) (by simp [wword]) (by simp [wword])
          (oadj laws (W.passWord c ((U ++ U).map ty)))) := by
  have hG := readingGens_laws (ty := ty) (sp := fun _ => 0) (par := fun _ _ => 0)
  have hc := phys_proj hW hG (isCentral_unit laws) (Diag.wordMul U)
  have key := oadj_passWord_natural hW (obimod_phys hW hG (isCentral_unit laws) (Diag.wordMul U)) hc.1 hc.2
      (lettersPass_phys hW hG (fun k => k.elim) (Diag.wordMul U)) c
  have hm := heq_phys_wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) hW U
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) rfl rfl HEq.rfl (heq_otensor rfl rfl (by simp [wword]) rfl HEq.rfl hm.symm)).trans
    ((heq_of_eq key).trans ?_)
  exact heq_ocomp (by simp [wword]) (by simp [wword]) rfl (heq_otensor (by simp [wword]) rfl rfl rfl hm HEq.rfl)
    (heq_ocast _ _ _).symm

/-- **The product of the whole algebra of a word absorbs the range projection of its second factor.** -/
theorem mulWord_projWord_right (ty : Fin p → W.T) (U : List (Fin p)) :
    ocomp laws (W.mulWord (U.map ty)) (otensor laws (oid laws (W.wword (U.map ty))) (W.projWord (U.map ty))) =
      W.mulWord (U.map ty) := by
  have hG := readingGens_laws (ty := ty) (sp := fun _ => 0) (par := fun _ _ => 0)
  have hc := phys_proj hW hG (isCentral_unit laws) (Diag.wordMul U)
  have hm := heq_phys_wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) hW U
  have hπ := obimod_projWord hW (U.map ty)
  have e1 : ocomp laws (W.mulWord (U.map ty)) (otensor laws (W.projWord (U.map ty)) (W.projWord (U.map ty))) =
      W.mulWord (U.map ty) := by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) rfl hm.symm
        ((heq_projWord_append hW _ _).symm.trans (congr_arg_heq W.projWord (List.map_append ..).symm))).trans ?_
    rw [hc.1]
    exact hm
  calc ocomp laws (W.mulWord (U.map ty)) (otensor laws (oid laws (W.wword (U.map ty))) (W.projWord (U.map ty)))
      = ocomp laws (ocomp laws (W.mulWord (U.map ty)) (otensor laws (W.projWord (U.map ty))
          (W.projWord (U.map ty)))) (otensor laws (oid laws (W.wword (U.map ty))) (W.projWord (U.map ty))) := by
        rw [e1]
    _ = W.mulWord (U.map ty) := by
        rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hπ, ocomp_oid_right, projWord_idem hW,
            e1]

end Letters

/-! ### The caps pass the words of whole types -/

section Caps

variable (hW : W.Laws)
include hW

/-- **The cap of a letter passes the cabled passage**: the passage of a word of whole types through the dual of a
letter and the letter, followed by their cap, is the cap beside the range projection of the word. -/
theorem passPhysWord_cap :
    ∀ (U : List W.T) (c : Fin R.letters), ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
        (W.passPhysWord U [R.dual c, c]) = ocast R rfl (by simp) (otensor laws (W.projWord U) (ocap laws c))
  | [], c => by
    have hcap : R.OBimod laws (ocap laws c) := obimod_ocap laws c
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl HEq.rfl (W.heq_passPhysWord_nil [R.dual c, c])).trans ?_
    refine (heq_of_eq (ocomp_oid_right laws _)).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    show HEq (otensor laws (ocap laws c) (oid laws [])) (otensor laws (oid laws []) (ocap laws c))
    rw [oid_nil_otensor laws _ hcap.1, otensor_oid_nil laws _ hcap.1]
    exact heq_ocast _ _ _
  | t :: U, c => by
    have ih := passPhysWord_cap U c
    have hcap : R.OBimod laws (ocap laws c) := obimod_ocap laws c
    have hPW := obimod_passPhysWord hW U [R.dual c, c]
    have hcU : R.OBimod laws (otensor laws (ocap laws c) (oid laws (W.wword U))) := obimod_otensor hcap
        (obimod_oid laws _)
    have e1 : HEq (otensor laws (ocap laws c) (oid laws (W.wword (t :: U))))
        (otensor laws (otensor laws (ocap laws c) (oid laws (W.word t))) (oid laws (W.wword U))) :=
        (heq_otensor rfl rfl (W.wword_cons t U) (W.wword_cons t U) HEq.rfl
          ((heq_oid (W.wword_cons t U)).trans (heq_oid_append _ _))).trans (heq_otensor_assoc _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e1
        (heq_passPhysWord_cons_two hW t U (R.dual c) c)).trans ?_
    rw [ocomp_assoc, ← otensor_ocomp_oid _ _ _ (obimod_passPhys hW t _), hW.pass_cap]
    have e2 : HEq (otensor laws (ocast R (u' := W.word t ++ [R.dual c, c]) (v' := [] ++ W.word t) rfl (by simp)
            (otensor laws (W.proj t) (ocap laws c))) (oid laws (W.wword U)))
        (otensor laws (W.proj t) (otensor laws (ocap laws c) (oid laws (W.wword U)))) :=
        (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    refine (heq_ocomp rfl (by simp) (by simp) e2 (heq_ocast _ _ _)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hcU, ocomp_oid_right, ih]
    refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_projWord_cons t U).symm HEq.rfl

/-- **The cap of a letter carried across a word of whole types**: the inverse passage of the dual letter back through
the word followed by the cap is the cap after the passage of the letter through the word. -/
theorem passWord_cap (U : List W.T) (c : Fin R.letters) :
    HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))))
      (ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U) (by simp) (by simp)
          (otensor laws (u := [R.dual c]) (v := [R.dual c]) (u' := W.wword U ++ [c]) (v' := [c] ++ W.wword U)
            (oid laws [R.dual c]) (W.passWord c U)))) := by
  have hcap : R.OBimod laws (ocap laws c) := obimod_ocap laws c
  have hπ := obimod_projWord hW U
  have hq := obimod_passWord hW (R.dual c) U
  have hqa := obimod_oadj laws hq
  have hp := obimod_passWord hW c U
  -- the cabled passage followed by the cap
  have E1 : HEq (ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
        (ocomp laws (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))
          (ocast R (u' := W.wword U ++ [R.dual c, c]) (v' := [R.dual c] ++ (W.wword U ++ [c])) (by simp) (by simp)
            (otensor laws (W.passWord (R.dual c) U) (oid laws [c]))))) (otensor laws (W.projWord U) (ocap laws c)) := by
    refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_passPhysWord_two hW U (R.dual c) c)).symm.trans ?_
    rw [passPhysWord_cap hW U c]
    exact heq_ocast _ _ _
  -- the passage of the dual letter after its inverse is the range projection
  have E2 : ocomp laws (ocast R (u' := W.wword U ++ [R.dual c, c]) (v' := [R.dual c] ++ (W.wword U ++ [c])) (by simp)
          (by simp) (otensor laws (W.passWord (R.dual c) U) (oid laws [c])))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))) =
      ocast R rfl (by simp) (otensor laws (otensor laws (oid laws [R.dual c]) (W.projWord U)) (oid laws [c])) := by
    apply eq_of_heq
    refine (heq_ocomp rfl (by simp) (by simp) (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
    rw [← otensor_ocomp_oid _ _ _ hqa, passWord_coisom hW (R.dual c) U]
    exact (heq_ocast _ _ _).symm
  -- the inverse passage lands in the range of the projection
  have E3 : ocomp laws (otensor laws (W.projWord U) (oid laws [R.dual c])) (oadj laws (W.passWord (R.dual c) U)) =
      oadj laws (W.passWord (R.dual c) U) := by
    have h := congrArg (oadj laws) (passWord_in hW (R.dual c) U)
    rw [oadj_ocomp, oadj_otensor laws _ _ hπ.2.2 (leftComm_oid laws _), oadj_projWord hW U, oadj_oid] at h
    exact h
  -- the cap after the inverse passage absorbs the range projection
  have S1 : ocomp laws (otensor laws (oid laws (W.wword U)) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))) =
      ocomp laws (otensor laws (W.projWord U) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))) := by
    have e2 : ocomp laws (otensor laws (W.projWord U) (oid laws [R.dual c, c]))
          (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
            (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))) =
        ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])) := by
      apply eq_of_heq
      refine (heq_ocomp rfl (by simp) (by simp)
          ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
              ((heq_oid (by simp)).trans (heq_oid_append [R.dual c] [c]))).trans (heq_otensor_assoc _ _ _).symm)
          (heq_ocast _ _ _)).trans ?_
      rw [← otensor_ocomp_oid _ _ _ hqa, E3]
      exact (heq_ocast _ _ _).symm
    calc _ = ocomp laws (otensor laws (oid laws (W.wword U)) (ocap laws c))
          (ocomp laws (otensor laws (W.projWord U) (oid laws [R.dual c, c]))
            (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
              (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) := by rw [e2]
      _ = _ := by
          rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hπ hcap, ocomp_oid_left laws _ hπ.1, ocomp_oid_right]
  -- the range projection beside the cap is the cabled passage followed by the cap
  have S2 : HEq (ocomp laws (otensor laws (W.projWord U) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))))
      (ocomp laws (ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
          (ocomp laws (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))
            (ocast R (u' := W.wword U ++ [R.dual c, c]) (v' := [R.dual c] ++ (W.wword U ++ [c])) (by simp) (by simp)
              (otensor laws (W.passWord (R.dual c) U) (oid laws [c])))))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) := heq_ocomp rfl rfl (by simp) E1.symm
      HEq.rfl
  -- the passage of the dual letter after its inverse is absorbed by the passage of the letter
  have S3 : ocomp laws (ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
          (ocomp laws (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))
            (ocast R (u' := W.wword U ++ [R.dual c, c]) (v' := [R.dual c] ++ (W.wword U ++ [c])) (by simp) (by simp)
              (otensor laws (W.passWord (R.dual c) U) (oid laws [c])))))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))) =
      ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
        (ocomp laws (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))
          (ocast R rfl (by simp) (otensor laws (otensor laws (oid laws [R.dual c]) (W.projWord U)) (oid laws [c])))) :=
        by
    rw [← ocomp_assoc, ← ocomp_assoc, E2]
  have S4 : HEq (ocomp laws (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c] ++ (W.wword U ++ [c])) rfl (by simp)
          (otensor laws (otensor laws (oid laws [R.dual c]) (W.projWord U)) (oid laws [c]))))
      (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U)) := by
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _))).trans ?_
    rw [← otensor_oid_ocomp _ _ _ hp, passWord_in hW c U]
  refine (heq_of_eq S1).trans (S2.trans ((heq_of_eq S3).trans ?_))
  exact heq_ocomp rfl (by simp) rfl HEq.rfl (S4.trans (heq_ocast _ _ _).symm)

end Caps

/-! ### The cabled crossings -/

section Moves

variable (hW : W.Laws)
include hW

/-- **The cabled crossings land in the range projection of the moved word.** -/
theorem projWord_moveLeftW (t : W.T) :
    ∀ U V : List W.T, ocomp laws (W.projWord (t :: (U ++ V))) (W.moveLeftW t U V) = W.moveLeftW t U V
  | [], V => projWord_idem hW (t :: V)
  | t' :: U, V => by
    have hP := obimod_projWord hW (U ++ V)
    have hA : ocomp laws (W.projWord (t :: (t' :: U ++ V)))
          (ocast R (u' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) (v' := W.wword (t :: (t' :: U ++ V))) rfl
            (by simp [wword]) (otensor laws (W.cross t' t) (W.projWord (U ++ V)))) =
        ocast R (u' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) (v' := W.wword (t :: (t' :: U ++ V))) rfl
          (by simp [wword]) (otensor laws (W.cross t' t) (W.projWord (U ++ V))) := by
      apply eq_of_heq
      have hπ : HEq (W.projWord (t :: (t' :: U ++ V)))
          (otensor laws (otensor laws (W.proj t) (W.proj t')) (W.projWord (U ++ V))) := (W.heq_projWord_cons t _).trans
          ((heq_otensor rfl rfl (W.wword_cons t' _) (W.wword_cons t' _) HEq.rfl (W.heq_projWord_cons t' _)).trans
            (heq_otensor_assoc _ _ _).symm)
      refine (heq_ocomp rfl (by simp [wword]) (by simp [wword]) hπ (heq_ocast _ _ _)).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_cross t' t) hP, proj_cross hW t' t, projWord_idem hW]
      exact (heq_ocast _ _ _).symm
    show ocomp laws (W.projWord (t :: (t' :: U ++ V))) (ocomp laws _ _) = ocomp laws _ _
    rw [ocomp_assoc, hA]

/-- **The cabled crossings past a word beside a further word** are the cabled crossings past the word beside the
range projection of the further word. -/
theorem heq_moveLeftW_append (t : W.T) :
    ∀ U V : List W.T, HEq (W.moveLeftW t U V) (otensor laws (W.moveLeftW t U []) (W.projWord V))
  | [], V => (W.heq_projWord_cons t V).trans
      (heq_otensor (wword_single t).symm (wword_single t).symm rfl rfl (heq_projWord_single hW t).symm HEq.rfl)
  | t' :: U, V => by
    have ih := heq_moveLeftW_append t U V
    have hPV := obimod_projWord hW V
    have hB0 : R.OBimod laws (ocast R (u' := W.wword (t' :: U ++ [t]))
          (v' := (W.word t' ++ W.word t) ++ W.wword (U ++ [])) (by simp [wword]) (by simp [wword])
          (otensor laws (W.proj t') (W.moveLeftW t U []))) := obimod_ocast _ _
        (obimod_otensor (hW.obimod_proj t') (obimod_moveLeftW hW t U []))
    show HEq (ocomp laws _ _) (otensor laws (ocomp laws _ _) (W.projWord V))
    rw [← projWord_idem hW V, ← otensor_ocomp_obimod laws _ _ _ _ hB0 hPV]
    refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ ?_
    · refine (heq_ocast _ _ _).trans
        ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_projWord_append hW U V)).trans
          ((heq_otensor_assoc _ _ _).symm.trans ?_))
      exact heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl
        ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (congr_arg_heq W.projWord (List.append_nil U)).symm).trans
          (heq_ocast _ _ _).symm) HEq.rfl
    · exact (heq_ocast _ _ _).trans
        ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ih).trans
          ((heq_otensor_assoc _ _ _).symm.trans
            (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))

/-- **The cabled crossings without the range projections**: moving a type left past `t' U` is moving it past `U`
and then crossing it with `t'`. -/
theorem heq_moveLeftW_cons (t t' : W.T) (U V : List W.T) :
    HEq (W.moveLeftW t (t' :: U) V)
      (ocomp laws (otensor laws (W.cross t' t) (oid laws (W.wword (U ++ V))))
        (ocast R (u' := W.word t' ++ W.wword (U ++ t :: V)) (v' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) rfl
          (by simp [wword]) (otensor laws (oid laws (W.word t')) (W.moveLeftW t U V)))) := by
  have hML := projWord_moveLeftW hW t U V
  have hP := obimod_projWord hW (U ++ V)
  have hPt := obimod_projWord hW (t :: (U ++ V))
  have eB : otensor laws (W.proj t') (W.moveLeftW t U V) =
      ocomp laws (otensor laws (W.proj t') (W.projWord (t :: (U ++ V))))
        (otensor laws (oid laws (W.word t')) (W.moveLeftW t U V)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hPt, ocomp_oid_right, hML]
  have eA : ocomp laws (otensor laws (W.cross t' t) (W.projWord (U ++ V)))
        (ocast R (u' := W.word t' ++ W.wword (t :: (U ++ V))) (v' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) rfl
          (by simp [wword]) (otensor laws (W.proj t') (W.projWord (t :: (U ++ V))))) =
      ocomp laws (otensor laws (W.cross t' t) (oid laws (W.wword (U ++ V))))
        (ocast R (u' := W.word t' ++ W.wword (t :: (U ++ V))) (v' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) rfl
          (by simp [wword]) (otensor laws (oid laws (W.word t')) (W.projWord (t :: (U ++ V))))) := by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) rfl rfl HEq.rfl
        ((heq_ocast _ _ _).trans
          ((heq_otensor rfl rfl (W.wword_cons t _) (W.wword_cons t _) HEq.rfl (W.heq_projWord_cons t _)).trans
            (heq_otensor_assoc _ _ _).symm))).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (hW.obimod_proj t') (hW.obimod_proj t)) hP,
        cross_proj hW t' t, projWord_idem hW]
    refine HEq.symm ((heq_ocomp (by simp [wword]) rfl rfl HEq.rfl
          ((heq_ocast _ _ _).trans
            ((heq_otensor rfl rfl (W.wword_cons t _) (W.wword_cons t _) HEq.rfl (W.heq_projWord_cons t _)).trans
              (heq_otensor_assoc _ _ _).symm))).trans ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) (hW.obimod_proj t)) (obimod_oid laws _),
        cross_proj_right hW t' t, ocomp_oid_left laws _ hP.1]
  show HEq (ocomp laws _ _) _
  refine (heq_ocomp (u' := W.word t' ++ W.wword (U ++ t :: V)) (by simp [wword]) rfl (by simp [wword]) (heq_ocast _ _ _)
      ((heq_ocast _ _ _).trans
        (heq_ocast (u' := W.word t' ++ W.wword (U ++ t :: V)) (v' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) rfl
          (by simp [wword]) _).symm)).trans ?_
  rw [eB, ← ocomp_ocast_rfl_left, ocomp_assoc, eA, ← ocomp_assoc, ocomp_ocast_rfl_left, ← otensor_oid_ocomp _ _ _ hPt,
      hML]

end Moves

/-! ### The charts pass the words of whole types -/

section Charts

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- **The chart of a piece passes a word of whole types**: the passage of the word through the letter of the piece
and its dual after the chart is the chart after the whole type of the piece is carried left past the word. -/
theorem passPhysWord_chart (a : Fin p) :
    ∀ U : List W.T, ocomp laws (W.passPhysWord U [base a, R.dual (base a)])
        (otensor laws (oid laws (W.wword U)) (Ch.chart a)) =
      ocomp laws (otensor laws (Ch.chart a) (oid laws (W.wword U)))
        (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
          (by simp [wword]) (W.moveLeftW (Ch.ty a) U []))
  | [] => by
    have hχ := hC.obimod_chart a
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_nil [base a, R.dual (base a)]) HEq.rfl).trans ?_
    refine (heq_of_eq (ocomp_oid_left laws (otensor laws (oid laws (W.wword [])) (Ch.chart a))
          (obimod_otensor (obimod_oid laws _) hχ).1)).trans ?_
    refine (heq_of_eq (oid_nil_otensor laws (Ch.chart a) hχ.1)).trans ?_
    refine HEq.symm ((heq_ocomp (u' := W.word (Ch.ty a)) (v' := W.word (Ch.ty a)) (by simp [wword]) (by simp) (by simp)
          ((heq_of_eq (otensor_oid_nil laws _ hχ.1)).trans (heq_ocast _ _ _))
          ((heq_ocast _ _ _).trans (heq_projWord_single hW (Ch.ty a)))).trans ?_)
    rw [hC.chart_proj a]
  | t' :: U => by
    have ih := passPhysWord_chart a U
    have hχ := hC.obimod_chart a
    have hPW := obimod_passPhysWord hW U [base a, R.dual (base a)]
    have hχ1 : R.OBimod laws (otensor laws (Ch.chart a) (oid laws (W.wword U))) := obimod_otensor hχ (obimod_oid laws _)
    have h1χ : R.OBimod laws (otensor laws (oid laws (W.word t')) (Ch.chart a)) := obimod_otensor (obimod_oid laws _) hχ
    -- the inner passage, the chart passing the whole type `t'`, and the crossing with `t'`
    have hL : HEq (ocomp laws (W.passPhysWord (t' :: U) [base a, R.dual (base a)])
          (otensor laws (oid laws (W.wword (t' :: U))) (Ch.chart a)))
        (ocomp laws (otensor laws (otensor laws (Ch.chart a) (oid laws (W.word t'))) (oid laws (W.wword U)))
          (ocomp laws (otensor laws (W.cross t' (Ch.ty a)) (oid laws (W.wword U)))
            (ocast R (u' := W.word t' ++ (W.wword U ++ W.word (Ch.ty a)))
              (v' := (W.word t' ++ W.word (Ch.ty a)) ++ W.wword U) rfl (by simp)
              (otensor laws (oid laws (W.word t'))
                (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
                  (by simp [wword]) (W.moveLeftW (Ch.ty a) U [])))))) := by
      have e1 : HEq (otensor laws (oid laws (W.wword (t' :: U))) (Ch.chart a))
          (otensor laws (oid laws (W.word t')) (otensor laws (oid laws (W.wword U)) (Ch.chart a))) :=
          (heq_otensor (W.wword_cons t' U) (W.wword_cons t' U) rfl rfl
            ((heq_oid (W.wword_cons t' U)).trans (heq_oid_append _ _)) HEq.rfl).trans (heq_otensor_assoc _ _ _)
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
          (heq_passPhysWord_cons_two hW t' U (base a) (R.dual (base a))) e1).trans ?_
      rw [← ocomp_assoc, ocomp_ocast_rfl_left, ← otensor_oid_ocomp _ _ _ hPW, ih, otensor_oid_ocomp _ _ _ hχ1]
      have e2 : HEq (ocast R (u' := W.word t' ++ (W.wword U ++ W.word (Ch.ty a)))
            (v' := (W.word t' ++ [base a, R.dual (base a)]) ++ W.wword U) rfl (by simp)
            (ocomp laws (otensor laws (oid laws (W.word t')) (otensor laws (Ch.chart a) (oid laws (W.wword U))))
              (otensor laws (oid laws (W.word t'))
                (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
                  (by simp [wword]) (W.moveLeftW (Ch.ty a) U [])))))
          (ocomp laws (otensor laws (otensor laws (oid laws (W.word t')) (Ch.chart a)) (oid laws (W.wword U)))
            (ocast R (u' := W.word t' ++ (W.wword U ++ W.word (Ch.ty a)))
              (v' := (W.word t' ++ W.word (Ch.ty a)) ++ W.wword U) rfl (by simp)
              (otensor laws (oid laws (W.word t'))
                (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
                  (by simp [wword]) (W.moveLeftW (Ch.ty a) U []))))) := (heq_ocast _ _ _).trans
          (heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _).symm)
      refine (heq_ocomp rfl rfl rfl HEq.rfl e2).trans ?_
      rw [ocomp_assoc, ← otensor_ocomp_oid _ _ _ h1χ, hC.chart_pass a t',
          otensor_ocomp_oid _ _ _ (hW.obimod_cross t' (Ch.ty a)), ← ocomp_assoc]
    -- the cabled crossings past `t' U` are the crossings with `t'` after those past `U`
    have hR : HEq (ocomp laws (otensor laws (Ch.chart a) (oid laws (W.wword (t' :: U))))
          (ocast R (u' := W.wword (t' :: U) ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword (t' :: U))
            (by simp [wword]) (by simp [wword]) (W.moveLeftW (Ch.ty a) (t' :: U) [])))
        (ocomp laws (otensor laws (otensor laws (Ch.chart a) (oid laws (W.word t'))) (oid laws (W.wword U)))
          (ocomp laws (otensor laws (W.cross t' (Ch.ty a)) (oid laws (W.wword U)))
            (ocast R (u' := W.word t' ++ (W.wword U ++ W.word (Ch.ty a)))
              (v' := (W.word t' ++ W.word (Ch.ty a)) ++ W.wword U) rfl (by simp)
              (otensor laws (oid laws (W.word t'))
                (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
                  (by simp [wword]) (W.moveLeftW (Ch.ty a) U [])))))) := by
      refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        ((heq_otensor rfl rfl (W.wword_cons t' U) (W.wword_cons t' U) HEq.rfl
            ((heq_oid (W.wword_cons t' U)).trans (heq_oid_append _ _))).trans (heq_otensor_assoc _ _ _).symm)
        ((heq_ocast _ _ _).trans ((heq_moveLeftW_cons hW (Ch.ty a) t' U []).trans ?_))
      exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_oid (by simp)))
        ((heq_ocast _ _ _).trans
          ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_ocast _ _ _).symm).trans
            (heq_ocast _ _ _).symm))
    exact eq_of_heq (hL.trans hR.symm)

/-- **The letter of a piece carried across a word of whole types after the chart**: the passage of the letter through
the word beside the dual letter, after the chart, is the inverse passage of the dual letter back through the word after
the chart, once the whole type of the piece is carried left past the word. -/
theorem passWord_chart (a : Fin p) (U : List W.T) :
    ocomp laws (ocast R (u' := W.wword U ++ [base a, R.dual (base a)])
          (v' := [base a] ++ (W.wword U ++ [R.dual (base a)])) (by simp) (by simp)
          (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)])))
        (otensor laws (oid laws (W.wword U)) (Ch.chart a)) =
      ocomp laws (otensor laws (u := [base a]) (v := [base a]) (oid laws [base a])
          (oadj laws (W.passWord (R.dual (base a)) U)))
        (ocomp laws (otensor laws (v := [base a, R.dual (base a)]) (Ch.chart a) (oid laws (W.wword U)))
          (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
            (by simp [wword]) (W.moveLeftW (Ch.ty a) U []))) := by
  have h3 := passPhysWord_chart hW hC a U
  have hp := obimod_passWord hW (base a) U
  have hqa := obimod_oadj laws (obimod_passWord hW (R.dual (base a)) U)
  have eX : ocomp laws (otensor laws (oid laws [base a]) (otensor laws (W.projWord U) (oid laws [R.dual (base a)])))
        (ocast R (u' := W.wword U ++ [base a, R.dual (base a)]) (v' := [base a] ++ (W.wword U ++ [R.dual (base a)]))
          (by simp) (by simp) (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)]))) =
      ocast R (u' := W.wword U ++ [base a, R.dual (base a)]) (v' := [base a] ++ (W.wword U ++ [R.dual (base a)]))
        (by simp) (by simp) (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)])) := by
    apply eq_of_heq
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_
    rw [← otensor_ocomp_oid _ _ _ hp, passWord_out hW (base a) U]
    exact (heq_ocast _ _ _).symm
  have E : ocomp laws (otensor laws (oid laws [base a]) (oadj laws (W.passWord (R.dual (base a)) U)))
        (ocomp laws (ocomp laws (otensor laws (oid laws [base a]) (W.passWord (R.dual (base a)) U))
            (ocast R (u' := W.wword U ++ [base a, R.dual (base a)]) (v' := [base a] ++ (W.wword U ++ [R.dual (base a)]))
              (by simp) (by simp) (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)]))))
          (otensor laws (oid laws (W.wword U)) (Ch.chart a))) =
      ocomp laws (ocast R (u' := W.wword U ++ [base a, R.dual (base a)])
          (v' := [base a] ++ (W.wword U ++ [R.dual (base a)])) (by simp) (by simp)
          (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)])))
        (otensor laws (oid laws (W.wword U)) (Ch.chart a)) := by
    rw [ocomp_assoc, ocomp_assoc, ← otensor_oid_ocomp _ _ _ hqa, passWord_isom hW (R.dual (base a)) U, eX]
  apply eq_of_heq
  refine HEq.symm ((heq_ocomp rfl rfl rfl HEq.rfl ((heq_of_eq h3.symm).trans
          (heq_ocomp rfl rfl rfl (heq_passPhysWord_two hW U (base a) (R.dual (base a))) HEq.rfl))).trans (heq_of_eq E))

end Charts

/-! ### The action of a whole letter on the dual letter -/

section DualAct

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (W) (Ch : W.LocalCharts rd) in
/-- **The action of the whole letter of a piece on the dual letter**: the chart bent to the left, `(cap ⊗ 1)(1 ⊗ P_a)`.
-/
def dualAct (a : Fin p) : R.OMap ([R.dual (base a)] ++ W.word (Ch.ty a)) [R.dual (base a)] :=
  ocast R rfl (List.nil_append _) (ocomp laws (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)]))
    (ocast R (v := [R.dual (base a)] ++ [base a, R.dual (base a)])
      (v' := [R.dual (base a), base a] ++ [R.dual (base a)]) rfl rfl
      (otensor laws (oid laws [R.dual (base a)]) (Ch.chart a))))

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws)
include hW hC

omit hW in
/-- The action on the dual letter is a bimodule map. -/
theorem obimod_dualAct (a : Fin p) :
    R.OBimod laws (W.dualAct Ch a) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (hC.obimod_chart a))))

omit hW in
/-- **The chart carries the product of the whole letter to the action on the dual letter**: `P_a m_a =
(1 ⊗ λ'_a)(P_a ⊗ 1)`. -/
theorem chart_mul_dualAct (a : Fin p) :
    ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) =
      ocomp laws (ocast R (u' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) (v' := [base a, R.dual (base a)])
          rfl rfl (otensor laws (oid laws [base a]) (W.dualAct Ch a)))
        (ocast R (u' := W.word (Ch.ty a) ++ W.word (Ch.ty a))
          (v' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) rfl (by simp)
          (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a))))) := by
  have hχ := hC.obimod_chart a
  have hc1 : R.OBimod laws (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])) := obimod_otensor
      (obimod_ocap laws _) (obimod_oid laws _)
  rw [hC.chart_mul a]
  apply eq_of_heq
  refine (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
  refine HEq.symm ((heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_)
  have e1 : HEq (otensor laws (oid laws [base a]) (W.dualAct Ch a))
      (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (otensor laws (oid laws [base a])
          (ocast R (v := [R.dual (base a)] ++ [base a, R.dual (base a)])
            (v' := [R.dual (base a), base a] ++ [R.dual (base a)]) rfl rfl
            (otensor laws (oid laws [R.dual (base a)]) (Ch.chart a))))) := by
    rw [← otensor_oid_ocomp _ _ _ hc1]
    exact heq_otensor rfl rfl rfl (List.nil_append _).symm HEq.rfl (heq_ocast _ _ _)
  refine (heq_ocomp rfl rfl (by simp) e1 HEq.rfl).trans ?_
  rw [← ocomp_assoc]
  refine heq_ocomp rfl (by simp) rfl HEq.rfl ?_
  have e2 : HEq (otensor laws (oid laws [base a])
        (ocast R (v := [R.dual (base a)] ++ [base a, R.dual (base a)])
          (v' := [R.dual (base a), base a] ++ [R.dual (base a)]) rfl rfl
          (otensor laws (oid laws [R.dual (base a)]) (Ch.chart a))))
      (otensor laws (oid laws [base a, R.dual (base a)]) (Ch.chart a)) :=
      (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans
      ((heq_otensor_assoc _ _ _).symm.trans
        (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl))
  refine (heq_ocomp rfl (by simp) (by simp) e2 HEq.rfl).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hχ hχ, ocomp_oid_left laws _ hχ.1, ocomp_oid_right]

/-- **The cap of the letter of a piece against the chart, across the inverse passage of the dual letter**: capping
the letter of the chart against the dual letter carried back through a word of whole types is the action on the dual
letter before the inverse passage, once the whole type of the piece is carried left past the word. -/
theorem oadj_passWord_chart (a : Fin p) (U : List W.T) :
    HEq (ocomp laws (otensor laws (oid laws (W.wword U))
          (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ W.word (Ch.ty a))
          (v' := W.wword U ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual (base a)) U)) (Ch.chart a))))
      (ocomp laws (oadj laws (W.passWord (R.dual (base a)) U))
        (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword U)))
          (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ W.word (Ch.ty a))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword U) (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword U ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword U) (by simp [wword])
                (by simp [wword]) (W.moveLeftW (Ch.ty a) U [])))))) := by
  have hχ := hC.obimod_chart a
  have hcap : R.OBimod laws (ocap laws (base a)) := obimod_ocap laws _
  have hqa := obimod_oadj laws (obimod_passWord hW (R.dual (base a)) U)
  have hp := obimod_passWord hW (base a) U
  -- the inverse passage beside the chart is the inverse passage after the chart
  have e1 : otensor laws (oadj laws (W.passWord (R.dual (base a)) U)) (Ch.chart a) =
      ocomp laws (otensor laws (oadj laws (W.passWord (R.dual (base a)) U)) (oid laws [base a, R.dual (base a)]))
        (otensor laws (oid laws ([R.dual (base a)] ++ W.wword U)) (Ch.chart a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hχ.1]
  have hF : R.OBimod laws (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ [base a])
        (v' := W.wword U ++ [R.dual (base a), base a]) rfl (by simp)
        (otensor laws (oadj laws (W.passWord (R.dual (base a)) U)) (oid laws [base a]))) := obimod_ocast _ _
      (obimod_otensor hqa (obimod_oid laws _))
  have hF' : R.OBimod laws (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ [base a])
        (v' := [R.dual (base a), base a] ++ W.wword U) (by simp) (by simp)
        (otensor laws (u := [R.dual (base a)]) (v := [R.dual (base a)]) (u' := W.wword U ++ [base a])
          (v' := [base a] ++ W.wword U) (oid laws [R.dual (base a)]) (W.passWord (base a) U))) := obimod_ocast _ _
      (obimod_otensor (obimod_oid laws _) hp)
  -- the cap across the inverse passage, beside the dual letter (the cap passage)
  have h2 : HEq (ocomp laws (otensor laws (oid laws (W.wword U))
          (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ [base a, R.dual (base a)])
          (v' := W.wword U ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual (base a)) U)) (oid laws [base a, R.dual (base a)]))))
      (ocomp laws (otensor laws (otensor laws (ocap laws (base a)) (oid laws (W.wword U))) (oid laws [R.dual (base a)]))
        (otensor laws (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ [base a])
            (v' := [R.dual (base a), base a] ++ W.wword U) (by simp) (by simp)
            (otensor laws (u := [R.dual (base a)]) (v := [R.dual (base a)]) (u' := W.wword U ++ [base a])
              (v' := [base a] ++ W.wword U) (oid laws [R.dual (base a)]) (W.passWord (base a) U)))
          (oid laws [R.dual (base a)]))) := by
    refine HEq.trans ?_ (heq_of_eq (otensor_ocomp_oid _ _ _ hF'))
    refine HEq.trans ?_ (heq_otensor (by simp) (by simp) rfl rfl (passWord_cap hW U (base a)) HEq.rfl)
    rw [otensor_ocomp_oid _ _ _ hF]
    refine heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm ?_
    exact (heq_ocast _ _ _).trans
      ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
          ((heq_oid (by simp)).trans (heq_of_eq (otensor_oid_oid laws [base a] [R.dual (base a)])).symm)).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))
  have hX : R.OBimod laws (ocast R (u' := W.wword U ++ [base a, R.dual (base a)])
        (v' := [base a] ++ (W.wword U ++ [R.dual (base a)])) (by simp) (by simp)
        (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)]))) := obimod_ocast _ _
      (obimod_otensor hp (obimod_oid laws _))
  -- the passage of the letter across the word, beside the dual letter, after the chart
  have h4 : ocomp laws (otensor laws (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ [base a])
            (v' := [R.dual (base a), base a] ++ W.wword U) (by simp) (by simp)
            (otensor laws (u := [R.dual (base a)]) (v := [R.dual (base a)]) (u' := W.wword U ++ [base a])
              (v' := [base a] ++ W.wword U) (oid laws [R.dual (base a)]) (W.passWord (base a) U)))
          (oid laws [R.dual (base a)]))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ W.word (Ch.ty a))
          (v' := (([R.dual (base a)] ++ W.wword U) ++ [base a]) ++ [R.dual (base a)]) rfl (by simp)
          (otensor laws (oid laws ([R.dual (base a)] ++ W.wword U)) (Ch.chart a))) =
      ocast R (u' := ([R.dual (base a)] ++ W.wword U) ++ W.word (Ch.ty a))
        (v' := ([R.dual (base a), base a] ++ W.wword U) ++ [R.dual (base a)]) (by simp) (by simp)
        (otensor laws (oid laws [R.dual (base a)])
          (ocomp laws (ocast R (u' := W.wword U ++ [base a, R.dual (base a)])
              (v' := [base a] ++ (W.wword U ++ [R.dual (base a)])) (by simp) (by simp)
              (otensor laws (W.passWord (base a) U) (oid laws [R.dual (base a)])))
            (otensor laws (oid laws (W.wword U)) (Ch.chart a)))) := by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [otensor_oid_ocomp _ _ _ hX]
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · exact (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _).symm))
    · exact (heq_ocast _ _ _).trans
        ((heq_otensor rfl rfl rfl rfl (heq_oid_append _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _))
  have hG : R.OBimod laws (otensor laws (u := [base a]) (v := [base a]) (oid laws [base a])
        (oadj laws (W.passWord (R.dual (base a)) U))) := obimod_otensor (obimod_oid laws _) hqa
  have hH : R.OBimod laws (otensor laws (v := [base a, R.dual (base a)]) (Ch.chart a) (oid laws (W.wword U))) :=
      obimod_otensor hχ (obimod_oid laws _)
  -- the cap against the inverse passage beside the dual letter is the inverse passage after the cap
  have h6a : HEq (ocomp laws (ocast R (u' := [R.dual (base a)] ++ ([base a] ++ (W.wword U ++ [R.dual (base a)])))
          (v' := ([] ++ W.wword U) ++ [R.dual (base a)]) (by simp) rfl
          (otensor laws (otensor laws (ocap laws (base a)) (oid laws (W.wword U))) (oid laws [R.dual (base a)])))
        (otensor laws (oid laws [R.dual (base a)])
          (otensor laws (u := [base a]) (v := [base a]) (oid laws [base a])
            (oadj laws (W.passWord (R.dual (base a)) U)))))
      (ocomp laws (oadj laws (W.passWord (R.dual (base a)) U))
        (otensor laws (v := []) (ocap laws (base a)) (oid laws ([R.dual (base a)] ++ W.wword U)))) := by
    have e3 : HEq (otensor laws (ocap laws (base a)) (oadj laws (W.passWord (R.dual (base a)) U)))
        (ocomp laws (oadj laws (W.passWord (R.dual (base a)) U))
          (otensor laws (v := []) (ocap laws (base a)) (oid laws ([R.dual (base a)] ++ W.wword U)))) := by
      refine HEq.symm ((heq_ocomp rfl (by simp) (by simp) (heq_of_eq (oid_nil_otensor laws _ hqa.1)).symm HEq.rfl).trans
          ?_)
      rw [otensor_ocomp_obimod laws _ _ _ _ hcap hqa, ocomp_oid_left laws _ hcap.1, ocomp_oid_right]
    refine HEq.trans ?_ e3
    refine (heq_ocomp (by simp) (by simp) (by simp)
        ((heq_ocast _ _ _).trans
          ((heq_otensor_assoc _ _ _).trans
            (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)))))
        ((heq_otensor_assoc _ _ _).symm.trans
          (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl))).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hqa.1]
  -- the cap against the chart beside the word is the action on the dual letter beside the word
  have h6b : HEq (ocomp laws (otensor laws (ocap laws (base a)) (oid laws ([R.dual (base a)] ++ W.wword U)))
        (otensor laws (u := [R.dual (base a)]) (v := [R.dual (base a)]) (oid laws [R.dual (base a)])
          (otensor laws (v := [base a, R.dual (base a)]) (Ch.chart a) (oid laws (W.wword U)))))
      (otensor laws (W.dualAct Ch a) (oid laws (W.wword U))) := by
    have hcχ : R.OBimod laws (ocast R (v := [R.dual (base a)] ++ [base a, R.dual (base a)])
          (v' := [R.dual (base a), base a] ++ [R.dual (base a)]) rfl rfl
          (otensor laws (oid laws [R.dual (base a)]) (Ch.chart a))) := obimod_ocast _ _
        (obimod_otensor (obimod_oid laws _) hχ)
    refine HEq.symm ((heq_otensor rfl (List.nil_append _) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        ((heq_of_eq (otensor_ocomp_oid _ _ _ hcχ)).trans ?_))
    exact HEq.symm (heq_ocomp (by simp) (by simp) (by simp)
        ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans (heq_otensor_assoc _ _ _).symm)
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))
  -- assemble
  rw [e1, ← ocomp_ocast_rfl_left, ocomp_assoc]
  refine (heq_ocomp rfl (by simp) (by simp) h2
      ((heq_ocast (v' := (([R.dual (base a)] ++ W.wword U) ++ [base a]) ++ [R.dual (base a)]) rfl (by simp)
          _).symm)).trans ?_
  rw [← ocomp_assoc, h4, passWord_chart hW hC a U, otensor_oid_ocomp _ _ _ hG, otensor_oid_ocomp _ _ _ hH]
  refine (heq_ocomp (by simp) (by simp) rfl
      ((heq_ocast (u' := [R.dual (base a)] ++ ([base a] ++ (W.wword U ++ [R.dual (base a)])))
          (v' := ([] ++ W.wword U) ++ [R.dual (base a)]) (by simp) rfl _).symm) (heq_ocast _ _ _)).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp rfl (by simp) (by simp) h6a HEq.rfl).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine heq_ocomp rfl (by simp) rfl HEq.rfl ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  exact heq_ocomp (by simp) (by simp) (by simp) h6b (heq_ocast _ _ _).symm

end DualAct

/-! ### The product chart of a path -/

section Product

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- **The middle of the chart after the product of the rest**: the inverse passage of the dual letter after the
product of the whole algebra of the rest is, given the product chart of the rest, the composition of the bent
endomorphisms after the chart of the rest beside the middle, after the inverse passage through the first factor. -/
theorem pathTail_mulWord (a : Fin p) (U : List (Fin p))
    (ih : ocomp laws (W.pathChart Ch U) (W.mulWord (U.map Ch.ty)) = ocomp laws (nestMul laws base U)
      (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))) :
    ocomp laws (pathTail Ch a U) (otensor laws (oid laws [R.dual (base a)]) (W.mulWord (U.map Ch.ty))) =
      ocomp laws (otensor laws (nestMul laws base U) (oid laws [R.dual (base a)]))
        (ocast R (u' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := (R.nflat base U ++ R.nflat base U) ++ [R.dual (base a)]) rfl (by simp)
          (ocomp laws (otensor laws (W.pathChart Ch U) (pathTail Ch a U))
            (ocast R (u' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
              (v' := W.wword (U.map Ch.ty) ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
              (otensor laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))
                (oid laws (W.wword (U.map Ch.ty))))))) := by
  have hP := obimod_pathChart hW hC U
  have hm := obimod_mulWord hW (U.map Ch.ty)
  have hq := obimod_passWord hW (R.dual (base a)) (U.map Ch.ty)
  have hP1 : R.OBimod laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)])) := obimod_otensor hP
      (obimod_oid laws _)
  have hPP : R.OBimod laws (otensor laws (W.pathChart Ch U) (W.pathChart Ch U)) := obimod_otensor hP hP
  simp only [pathTail]
  rw [← ocomp_assoc, oadj_passWord_mulWord hW Ch.ty U (R.dual (base a)), ocomp_assoc, ← otensor_ocomp_oid _ _ _ hm, ih,
      otensor_ocomp_oid _ _ _ hPP, ← ocomp_assoc]
  refine congrArg (fun F => ocomp laws (otensor laws (nestMul laws base U) (oid laws [R.dual (base a)])) F) ?_
  apply eq_of_heq
  refine (heq_ocomp (by simp) (by simp [wword]) (by simp) (heq_otensor_assoc _ _ _)
      ((heq_ocast _ _ _).trans
        (heq_oadj (by simp [wword]) (by simp [wword])
          ((congr_arg_heq (W.passWord (R.dual (base a))) (List.map_append ..)).trans
            (heq_passWord_append hW _ _ _))))).trans ?_
  rw [oadj_passStep _ _ hq hq, ocomp_assoc]
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine heq_ocomp (by simp) (by simp) rfl ?_ (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP1, ocomp_oid_right]

/-- **The middle of the chart capped against the chart of the first piece**: capping the letter of the chart of the
first piece against the dual letter of the middle of the chart is the middle of the chart after the action on the dual
letter, once the whole type of the piece is carried left past the rest. -/
theorem pathTail_chart (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (otensor laws (oid laws (R.nflat base U))
          (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
          (v' := R.nflat base U ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl (by simp)
          (otensor laws (pathTail Ch a U) (Ch.chart a))))
      (ocomp laws (pathTail Ch a U)
        (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
          (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                (W.moveLeftW (Ch.ty a) (U.map Ch.ty) [])))))) := by
  have hP := obimod_pathChart hW hC U
  have hχ := hC.obimod_chart a
  have hqa := obimod_oadj laws (obimod_passWord hW (R.dual (base a)) (U.map Ch.ty))
  have hcap1 : R.OBimod laws (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])) := obimod_otensor
      (obimod_ocap laws _) (obimod_oid laws _)
  have e1 : otensor laws (pathTail Ch a U) (Ch.chart a) =
      ocomp laws (otensor laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
          (oid laws [base a, R.dual (base a)]))
        (otensor laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty))) (Ch.chart a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hqa (obimod_oid laws _), ocomp_oid_left laws _ hχ.1]
  -- the cap commutes with the chart of the rest
  have e2 : HEq (ocomp laws (otensor laws (oid laws (R.nflat base U))
          (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (ocast R (u' := (W.wword (U.map Ch.ty) ++ [R.dual (base a)]) ++ [base a, R.dual (base a)])
          (v' := R.nflat base U ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl (by simp)
          (otensor laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
            (oid laws [base a, R.dual (base a)]))))
      (ocomp laws (otensor laws (W.pathChart Ch U) (oid laws ([] ++ [R.dual (base a)])))
        (ocast R (u' := (W.wword (U.map Ch.ty) ++ [R.dual (base a)]) ++ [base a, R.dual (base a)]) (by simp) rfl
          (otensor laws (oid laws (W.wword (U.map Ch.ty)))
            (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)]))))) := by
    have eP : HEq (ocast R (u' := (W.wword (U.map Ch.ty) ++ [R.dual (base a)]) ++ [base a, R.dual (base a)])
          (v' := R.nflat base U ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl (by simp)
          (otensor laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
            (oid laws [base a, R.dual (base a)])))
        (otensor laws (W.pathChart Ch U) (oid laws ([R.dual (base a), base a] ++ [R.dual (base a)]))) :=
        (heq_ocast _ _ _).trans
        ((heq_otensor_assoc _ _ _).trans
          (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
            ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (by simp)))))
    refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl eP).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hcap1, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
    refine HEq.symm ((heq_ocomp (by simp) (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hcap1.1]
  rw [e1, ← ocomp_ocast_rfl_left, ocomp_assoc]
  refine (heq_ocomp rfl (by simp) (by simp) e2 HEq.rfl).trans ?_
  rw [← ocomp_assoc]
  refine HEq.trans ?_ (heq_of_eq (ocomp_assoc laws _ _ _))
  refine heq_ocomp rfl (by simp) (by simp) (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_oid (by simp))) ?_
  exact (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) (heq_ocast _ _ _).symm).trans
    (oadj_passWord_chart hW hC a (U.map Ch.ty))

/-- **Two middles of the chart side by side**: the middle of the chart beside the word after the middle of the chart
is the chart of the rest beside the middle of the chart after the inverse passage of the dual letter. -/
theorem pathTail_pathTail (a : Fin p) (U : List (Fin p)) :
    ocomp laws (otensor laws (oid laws (R.nflat base U)) (pathTail Ch a U))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty))
          (v' := R.nflat base U ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl (by simp)
          (otensor laws (pathTail Ch a U) (oid laws (W.wword (U.map Ch.ty))))) =
      ocomp laws (otensor laws (W.pathChart Ch U) (pathTail Ch a U))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty))
          (v' := W.wword (U.map Ch.ty) ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))
            (oid laws (W.wword (U.map Ch.ty))))) := by
  have hP := obimod_pathChart hW hC U
  have hT := obimod_pathTail hW hC a U
  have hqa := obimod_oadj laws (obimod_passWord hW (R.dual (base a)) (U.map Ch.ty))
  have eT : otensor laws (pathTail Ch a U) (oid laws (W.wword (U.map Ch.ty))) =
      ocomp laws (otensor laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
          (oid laws (W.wword (U.map Ch.ty))))
        (otensor laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty))) (oid laws (W.wword (U.map Ch.ty)))) :=
        otensor_ocomp_oid _ _ _ hqa
  rw [eT, ← ocomp_ocast_rfl_left, ocomp_assoc]
  apply eq_of_heq
  refine heq_ocomp rfl (by simp) rfl ?_ (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) rfl rfl HEq.rfl
      ((heq_ocast _ _ _).trans
        ((heq_otensor_assoc _ _ _).trans
          (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)))))).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hP hT, ocomp_oid_left laws _ hP.1, ocomp_oid_right]

omit hW hC in
/-- The composition of the bent endomorphisms of a path is a bimodule map. -/
theorem obimod_nestMul (U : List (Fin p)) :
    R.OBimod laws (nestMul laws base U) := by
  unfold nestMul
  exact obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
      (obimod_otensor (obimod_capWord laws _) (obimod_oid laws _)))

/-- **The composition of the bent charts of `a U`**, written through the middles of the chart and the cap of the first
middle against the second chart. -/
theorem pathChart_mul_right (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (nestMul laws base (a :: U)) (otensor laws (W.pathChart Ch (a :: U)) (W.pathChart Ch (a :: U))))
      (ocomp laws (otensor laws (oid laws [(base a)])
          (ocomp laws (otensor laws (nestMul laws base U) (oid laws [(R.dual (base a))]))
            (ocast R (u' := ([(R.dual (base a))] ++ (W.wword (U.map Ch.ty))) ++
                ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))))
              (v' := ((R.nflat base U) ++ (R.nflat base U)) ++ [(R.dual (base a))]) rfl (by simp)
              (ocomp laws (otensor laws (oid laws (R.nflat base U)) (pathTail Ch a U))
                (ocast R (u' := ([(R.dual (base a))] ++ (W.wword (U.map Ch.ty))) ++
                    ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))))
                  (v' := (R.nflat base U) ++ ([(R.dual (base a))] ++ (W.wword (U.map Ch.ty)))) (by simp) (by simp)
                  (otensor laws (ocomp laws (otensor laws (oid laws (R.nflat base U))
                        (otensor laws (ocap laws (base a)) (oid laws [(R.dual (base a))])))
                      (ocast R (u' := ([(R.dual (base a))] ++ (W.wword (U.map Ch.ty))) ++ (W.word (Ch.ty a)))
                        (v' := (R.nflat base U) ++ ([(R.dual (base a)), (base a)] ++ [(R.dual (base a))])) rfl (by simp)
                        (otensor laws (pathTail Ch a U) (Ch.chart a)))) (oid laws (W.wword (U.map Ch.ty)))))))))
        (ocast R (u' := ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))) ++
            ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))))
          (v' := [(base a)] ++
            (([(R.dual (base a))] ++ (W.wword (U.map Ch.ty))) ++ ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty)))))
          (by simp) (by simp)
          (otensor laws (Ch.chart a)
            (oid laws ((W.wword (U.map Ch.ty)) ++ ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty)))))))) := by
  have hχ := hC.obimod_chart a
  have hT := obimod_pathTail hW hC a U
  have hμ1 : R.OBimod laws (otensor laws (nestMul laws base U) (oid laws [(R.dual (base a))])) := obimod_otensor
      (obimod_nestMul U) (obimod_oid laws _)
  have hPa : HEq (otensor laws (W.pathChart Ch (a :: U)) (W.pathChart Ch (a :: U)))
      (otensor laws (ocomp laws (otensor laws (oid laws [(base a)]) (pathTail Ch a U))
          (ocast R rfl (List.append_assoc [(base a)] [(R.dual (base a))] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))))
        (ocomp laws (otensor laws (oid laws [(base a)]) (pathTail Ch a U))
          (ocast R rfl (List.append_assoc [(base a)] [(R.dual (base a))] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))))) := heq_otensor (by simp [wword])
      (by simp [nflat_cons]) (by simp [wword]) (by simp [nflat_cons]) (heq_pathChart_cons Ch a U)
      (heq_pathChart_cons Ch a U)
  refine (heq_ocomp (by simp [wword]) (by simp [nflat_cons]) (by simp [nflat_cons]) (heq_nestMul_cons base a U)
      (hPa.trans (heq_ocast (u' := ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))) ++
            ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))))
          (v' := ([(base a)] ++ (R.nflat base U)) ++
            ([(R.dual (base a)), (base a)] ++ ((R.nflat base U) ++ [(R.dual (base a))]))) rfl (by simp) _).symm)).trans
    ?_
  rw [← ocomp_assoc, ocomp_ocast_rfl_left]
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl
      ((heq_ocast _ _ _).trans
        ((heq_capTensor hχ hT).trans
          (heq_ocast (u' := ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))) ++
              ((W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty))))
            (v' := [(base a)] ++ (((R.nflat base U) ++ (R.nflat base U)) ++ [(R.dual (base a))])) rfl (by simp)
            _).symm))).trans ?_
  rw [← ocomp_ocast_rfl_left, ocomp_assoc]
  refine heq_ocomp rfl (by simp) rfl ?_ HEq.rfl
  rw [WholeLifts.otensor_oid_ocomp _ _ _ hμ1]
  exact heq_ocomp rfl (by simp) rfl HEq.rfl
    ((heq_ocast _ _ _).trans (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _).symm))

/-- **The middles of the chart after the cap against the second chart**: the composition of the bent charts after
the middle of the chart beside the cap of the first middle against the second chart is the composition after the chart
beside the middle and the inverse passage, behind the action on the dual letter. -/
theorem pathChart_mul_right_tail (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (otensor laws (nestMul laws base U) (oid laws [R.dual (base a)]))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := (R.nflat base U ++ R.nflat base U) ++ [R.dual (base a)]) rfl (by simp)
          (ocomp laws (otensor laws (oid laws (R.nflat base U)) (pathTail Ch a U))
            (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
              (v' := R.nflat base U ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
              (otensor laws (ocomp laws (otensor laws (oid laws (R.nflat base U))
                    (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
                  (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
                    (v' := R.nflat base U ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl (by simp)
                    (otensor laws (pathTail Ch a U) (Ch.chart a)))) (oid laws (W.wword (U.map Ch.ty))))))))
      (ocomp laws (ocomp laws (otensor laws (nestMul laws base U) (oid laws [R.dual (base a)]))
          (ocast R (u' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
            (v' := (R.nflat base U ++ R.nflat base U) ++ [R.dual (base a)]) rfl (by simp)
            (ocomp laws (otensor laws (W.pathChart Ch U) (pathTail Ch a U))
              (ocast R (u' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
                (v' := W.wword (U.map Ch.ty) ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
                (otensor laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))
                  (oid laws (W.wword (U.map Ch.ty))))))))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
          (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
              (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
                (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
                (otensor laws (oid laws [R.dual (base a)])
                  (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                    (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                    (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (oid laws (W.wword (U.map Ch.ty)))))) := by
  have hΞ : R.OBimod laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
          (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
          (otensor laws (oid laws [R.dual (base a)])
            (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty))
              (by simp [wword]) (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) := obimod_ocomp
      (obimod_otensor (obimod_dualAct hC a) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocast _ _ (obimod_moveLeftW hW _ _ _))))
  have e1 := (heq_otensor rfl (by simp) rfl rfl (pathTail_chart hW hC a U)
        (HEq.refl (oid laws (W.wword (U.map Ch.ty))))).trans (heq_of_eq (otensor_ocomp_oid _ _ _ hΞ))
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl
      ((heq_ocast _ _ _).trans
        ((heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans
              (e1.trans (heq_ocomp (by simp) rfl (by simp)
                  (heq_ocast (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty))
                    (v' := R.nflat base U ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl (by simp) _).symm
                  (heq_ocast (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++
                      (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
                    (v' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty)) (by simp) rfl
                    _).symm)))).trans
          (heq_ocast (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
            (v' := (R.nflat base U ++ R.nflat base U) ++ [R.dual (base a)]) rfl (by simp) _).symm))).trans ?_
  rw [ocomp_assoc laws (otensor laws (oid laws (R.nflat base U)) (pathTail Ch a U)), pathTail_pathTail hW hC a U,
      ← ocomp_ocast_rfl_left, ocomp_assoc]

/-- **The chart of a piece beside a word, after the products**: the chart of the first letter beside the word after
the product of the letter and of the whole algebra of the word is the action on the dual letter beside the product,
behind the chart beside the letter. -/
theorem chart_mul_tensor (a : Fin p) (U : List (Fin p)) :
    ocomp laws (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))
        (otensor laws (W.mul (Ch.ty a)) (W.mulWord (U.map Ch.ty))) =
      ocomp laws (otensor laws (ocast R (u' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a)))
            (v' := [base a, R.dual (base a)]) rfl rfl (otensor laws (oid laws [base a]) (W.dualAct Ch a)))
          (W.mulWord (U.map Ch.ty)))
        (otensor laws (ocast R (u' := W.word (Ch.ty a) ++ W.word (Ch.ty a))
            (v' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) rfl (by simp)
            (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a)))))
          (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) := by
  have hχ := hC.obimod_chart a
  have hm := obimod_mulWord hW (U.map Ch.ty)
  have hχ1 : R.OBimod laws (ocast R (u' := W.word (Ch.ty a) ++ W.word (Ch.ty a))
        (v' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) rfl (by simp)
        (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a))))) := obimod_ocast _ _
      (obimod_otensor hχ (obimod_oid laws _))
  rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_mul _) (obimod_oid laws _), ocomp_oid_left laws _ hm.1,
      chart_mul_dualAct hC a, otensor_ocomp_obimod laws _ _ _ _ hχ1 hm, ocomp_oid_right]

/-- The chart after the product of the first letters, through the product law of the chart of the first piece. -/
theorem pathChart_mul_left_a (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (W.pathChart Ch (a :: U))
        (ocast R (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := W.wword (Ch.ty a :: U.map Ch.ty)) rfl (by simp [wword])
          (otensor laws (W.mul (Ch.ty a)) (W.mulWord (U.map Ch.ty)))))
      (ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
        (ocomp laws (ocast R (u' := ([base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) ++
              (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
            (v' := [base a] ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl (by simp)
            (otensor laws (ocast R (u' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a)))
                (v' := [base a, R.dual (base a)]) rfl rfl (otensor laws (oid laws [base a]) (W.dualAct Ch a)))
              (W.mulWord (U.map Ch.ty))))
          (otensor laws (ocast R (u' := W.word (Ch.ty a) ++ W.word (Ch.ty a))
              (v' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) rfl (by simp)
              (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a)))))
            (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))))) := by
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [nflat_cons]) (heq_pathChart_cons Ch a U)
      (heq_ocast _ _ _)).trans ?_
  rw [← ocomp_assoc]
  exact heq_ocomp rfl (by simp) rfl HEq.rfl
    ((heq_ocomp rfl (by simp [wword]) (by simp)
        (heq_ocast (u' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty))
          (v' := [base a] ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl
          (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty))) _)
        (heq_ocast (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := W.wword (Ch.ty a :: U.map Ch.ty)) rfl (by simp [wword]) _)).trans
      ((heq_of_eq (chart_mul_tensor hW hC a U)).trans (heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _).symm HEq.rfl)))

/-- The middle of the chart after the action on the dual letter beside a product, behind the first letter. -/
theorem pathTail_dualAct_tensor (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
        (ocast R (u' := ([base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) ++
            (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := [base a] ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl (by simp)
          (otensor laws (ocast R (u' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a)))
              (v' := [base a, R.dual (base a)]) rfl rfl (otensor laws (oid laws [base a]) (W.dualAct Ch a)))
            (W.mulWord (U.map Ch.ty)))))
      (otensor laws (oid laws [base a])
        (ocomp laws (pathTail Ch a U) (otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty))))) := by
  have hT := obimod_pathTail hW hC a U
  rw [otensor_oid_ocomp _ _ _ hT]
  refine heq_ocomp (by simp) rfl rfl HEq.rfl
    ((heq_ocast _ _ _).trans
      ((heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _)))

omit hW hC in
/-- The chart of the first letter beside the products, as the chart beside everything. -/
theorem chart_tensor_cast (a : Fin p) (U : List (Fin p)) :
    HEq (otensor laws (ocast R (u' := W.word (Ch.ty a) ++ W.word (Ch.ty a))
          (v' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) rfl (by simp)
          (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a)))))
        (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))))
      (ocast R (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
        (v' := [base a] ++
          (([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) (by simp)
        (by simp)
        (otensor laws (Ch.chart a)
          (oid laws (W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))))) :=
  (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
    ((heq_otensor_assoc _ _ _).trans
      ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))).trans
        (heq_ocast _ _ _).symm))

/-- The chart after the product of the first letters, with the action on the dual letter inside the middle. -/
theorem pathChart_mul_left_b (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
        (ocomp laws (ocast R (u' := ([base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) ++
              (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
            (v' := [base a] ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) rfl (by simp)
            (otensor laws (ocast R (u' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a)))
                (v' := [base a, R.dual (base a)]) rfl rfl (otensor laws (oid laws [base a]) (W.dualAct Ch a)))
              (W.mulWord (U.map Ch.ty))))
          (otensor laws (ocast R (u' := W.word (Ch.ty a) ++ W.word (Ch.ty a))
              (v' := [base a] ++ ([R.dual (base a)] ++ W.word (Ch.ty a))) rfl (by simp)
              (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a)))))
            (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))))))
      (ocomp laws (otensor laws (oid laws [base a])
          (ocomp laws (pathTail Ch a U) (otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty)))))
        (ocast R (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := [base a] ++
            (([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) (by simp)
          (by simp)
          (otensor laws (Ch.chart a)
            (oid laws (W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))))))) :=
  (heq_of_eq (ocomp_assoc laws _ _ _)).trans
    (heq_ocomp rfl (by simp) rfl (pathTail_dualAct_tensor hW hC a U) (chart_tensor_cast a U))

/-- **The chart after the product of the first letters**: the chart of `a U` after the products of the letters of
`a` and of the whole algebra of `U` is the middle of the chart after the action on the dual letter beside the product
of `U`, behind the chart of the first factor. -/
theorem pathChart_mul_left_core (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (W.pathChart Ch (a :: U))
        (ocast R (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := W.wword (Ch.ty a :: U.map Ch.ty)) rfl (by simp [wword])
          (otensor laws (W.mul (Ch.ty a)) (W.mulWord (U.map Ch.ty)))))
      (ocomp laws (otensor laws (oid laws [base a])
          (ocomp laws (pathTail Ch a U) (otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty)))))
        (ocast R (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := [base a] ++
            (([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) (by simp)
          (by simp)
          (otensor laws (Ch.chart a)
            (oid laws (W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))))))) :=
  (pathChart_mul_left_a hW hC a U).trans (pathChart_mul_left_b hW hC a U)

/-- **The chart of the first factor after the moved letter**: the chart of the first letter after its range
projection beside the cabled crossings is the cabled crossings beside the letter and its dual, after the chart. -/
theorem chart_proj_moveLeft (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (ocast R (u' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++
            (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (v' := [base a] ++
            (([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) (by simp)
          (by simp)
          (otensor laws (Ch.chart a) (oid laws (W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))))))
        (ocast R (u' := W.wword (Ch.ty a :: U.map Ch.ty) ++ W.wword (Ch.ty a :: U.map Ch.ty))
          (v' := (W.word (Ch.ty a) ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (by simp [wword]) (by simp [wword])
          (otensor laws (W.proj (Ch.ty a)) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty)))))
      (ocomp laws (otensor laws (oid laws [base a])
          (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
            (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
                (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
                (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))))))
        (ocast R (u' := (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := [base a] ++
            (([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))) (by simp)
          (by simp)
          (otensor laws (Ch.chart a)
            (oid laws (W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty))))))) := by
  have hχ := hC.obimod_chart a
  have hP := hW.obimod_proj (Ch.ty a)
  have hMLX : R.OBimod laws (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
        (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword]) (by simp [wword])
        (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))) := obimod_ocast _ _ (obimod_moveLeftW hW _ _ _)
  have eR : ocomp laws (otensor laws (oid laws [base a, R.dual (base a)])
          (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
            (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
            (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))))
        (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty))))) =
      otensor laws (Ch.chart a)
        (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
          (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hχ hMLX, ocomp_oid_left laws _ hχ.1, ocomp_oid_right]
  refine (heq_ocomp (by simp [wword]) (by simp) (by simp) (heq_ocast _ _ _)
      ((heq_ocast _ _ _).trans
        (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
          (heq_ocast (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
            (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
            (by simp [wword]) _).symm))).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _), hC.chart_proj a, ocomp_oid_left laws _ hMLX.1]
  exact HEq.symm ((heq_ocomp (by simp) (by simp) (by simp)
        ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans
          ((heq_otensor_assoc _ _ _).symm.trans
            (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws [base a] [R.dual (base a)]))
              HEq.rfl))) (heq_ocast _ _ _)).trans (heq_of_eq eR))

omit hC in
/-- The cabled crossings past a word beside a further word, beside the dual letter, as the crossings past the word
beside the range projection of the further word. -/
theorem dualAct_moveLeftW_a (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp)
          (by simp)
          (otensor laws (oid laws [R.dual (base a)])
            (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
              (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
              (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))))))
      (ocomp laws (otensor laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
          (oid laws (W.wword (U.map Ch.ty))))
        (otensor laws (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                (W.moveLeftW (Ch.ty a) (U.map Ch.ty) [])))) (W.projWord (U.map Ch.ty)))) :=
  heq_ocomp (by simp) (by simp) (by simp)
    ((heq_otensor rfl rfl rfl rfl HEq.rfl (WholeLifts.heq_oid_append _ _)).trans (heq_otensor_assoc _ _ _).symm)
    ((heq_ocast _ _ _).trans
      ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
          ((heq_ocast _ _ _).trans
            ((heq_moveLeftW_append hW (Ch.ty a) _ _).trans
              (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl
                (heq_ocast (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                  (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword]) _).symm
                HEq.rfl)))).trans
        ((heq_otensor_assoc _ _ _).symm.trans
          (heq_otensor (by simp) (by simp) rfl rfl
            (heq_ocast (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
              (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp) _).symm
            HEq.rfl))))

omit hC in
/-- The action on the dual letter after the crossings past a word, beside the range projection of a further word. -/
theorem dualAct_moveLeftW_b (a : Fin p) (U : List (Fin p)) :
    (ocomp laws (otensor laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
            (oid laws (W.wword (U.map Ch.ty))))
          (otensor laws (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
              (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
              (otensor laws (oid laws [R.dual (base a)])
                (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                  (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                  (W.moveLeftW (Ch.ty a) (U.map Ch.ty) [])))) (W.projWord (U.map Ch.ty)))) =
      otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
          (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (W.projWord (U.map Ch.ty)) := by
  have hML1 : R.OBimod laws (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
        (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
        (otensor laws (oid laws [R.dual (base a)])
          (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty))
            (by simp [wword]) (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) [])))) := obimod_ocast _ _
      (obimod_otensor (obimod_oid laws _) (obimod_ocast _ _ (obimod_moveLeftW hW _ _ _)))
  rw [otensor_ocomp_obimod laws _ _ _ _ hML1 (obimod_oid laws _), ocomp_oid_left laws _ (obimod_projWord hW _).1]

omit hC in
/-- **The action on the dual letter after the cabled crossings beside a further word** is the action after the
cabled crossings past the word, beside the range projection of the further word. -/
theorem dualAct_moveLeftW (a : Fin p) (U : List (Fin p)) :
    ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) (ocast R
          (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
          (by simp) (by simp) (otensor laws (oid laws [R.dual (base a)]) (ocast R (u' := W.wword (U.map Ch.ty) ++
            (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
            (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
            (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))))) =
      ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
        (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
        (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
              (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
                (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
                (otensor laws (oid laws [R.dual (base a)])
                  (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                    (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                    (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (W.projWord (U.map Ch.ty))) :=
  eq_of_heq ((dualAct_moveLeftW_a hW a U).trans ((heq_of_eq (dualAct_moveLeftW_b hW a U)).trans (heq_ocast _ _ _).symm))

/-- **The product of the rest after the action on the dual letter**: the product absorbs the range projection of
the second factor beside the action. -/
theorem mulWord_dualAct_proj (a : Fin p) (U : List (Fin p)) :
    ocomp laws (otensor laws (oid laws [R.dual (base a)]) (W.mulWord (U.map Ch.ty)))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
          (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
              (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
                (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
                (otensor laws (oid laws [R.dual (base a)])
                  (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                    (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                    (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (W.projWord (U.map Ch.ty)))) =
      ocomp laws (otensor laws (oid laws [R.dual (base a)]) (W.mulWord (U.map Ch.ty)))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
          (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
              (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
                (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
                (otensor laws (oid laws [R.dual (base a)])
                  (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                    (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                    (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (oid laws (W.wword (U.map Ch.ty))))) := by
  have hm := obimod_mulWord hW (U.map Ch.ty)
  have hπ := obimod_projWord hW (U.map Ch.ty)
  have hΞ : R.OBimod laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
          (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
          (otensor laws (oid laws [R.dual (base a)])
            (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a)) (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty))
              (by simp [wword]) (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) := obimod_ocomp
      (obimod_otensor (obimod_dualAct hC a) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocast _ _ (obimod_moveLeftW hW _ _ _))))
  have e1 : otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
          (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (W.projWord (U.map Ch.ty)) =
      ocomp laws (otensor laws (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) (W.projWord (U.map Ch.ty)))
        (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
            (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
              (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
              (otensor laws (oid laws [R.dual (base a)])
                (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                  (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                  (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (oid laws (W.wword (U.map Ch.ty)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΞ hπ, ocomp_oid_left laws _ hΞ.1, ocomp_oid_right]
  have e2 : ocomp laws (otensor laws (oid laws [R.dual (base a)]) (W.mulWord (U.map Ch.ty)))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty))
          (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
          (otensor laws (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) (W.projWord (U.map Ch.ty)))) =
      ocomp laws (otensor laws (oid laws [R.dual (base a)]) (W.mulWord (U.map Ch.ty)))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty))
          (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
          (oid laws (([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty)))) := by
    apply eq_of_heq
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl
        ((heq_ocast _ _ _).trans
          ((heq_otensor rfl rfl rfl rfl (WholeLifts.heq_oid_append _ _) HEq.rfl).trans
            (heq_otensor_assoc _ _ _)))).trans ?_
    rw [← otensor_oid_ocomp _ _ _ hm, mulWord_projWord_right hW Ch.ty U]
    refine HEq.symm ((heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_oid (by simp)))).trans ?_)
    rw [ocomp_oid_right]
  have hΞ1 : R.OBimod laws (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
          (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
            (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
            (otensor laws (oid laws [R.dual (base a)])
              (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (oid laws (W.wword (U.map Ch.ty)))) := obimod_otensor hΞ
      (obimod_oid laws _)
  apply eq_of_heq
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans
        ((heq_of_eq e1).trans
          (heq_ocomp (by simp) rfl (by simp)
            (heq_ocast (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty))
              (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp) _).symm
            (heq_ocast (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++
                (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
              (v' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.wword (U.map Ch.ty)) (by simp) rfl
              _).symm)))).trans ?_
  rw [ocomp_assoc, e2, ← ocomp_assoc]
  refine heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _)
        (heq_ocast _ _ _)).trans ((heq_of_eq (ocomp_oid_left laws _ hΞ1.1)).trans (heq_ocast _ _ _).symm))

/-- **The middle of the chart after the action and the product, behind the moved letter**: given the product chart
of the rest, it is the composition of the bent charts of the rest behind the action on the dual letter beside the
word. -/
theorem pathChart_mul_bracket (a : Fin p) (U : List (Fin p))
    (ih : ocomp laws (W.pathChart Ch U) (W.mulWord (U.map Ch.ty)) = ocomp laws (nestMul laws base U)
      (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))) :
    ocomp laws (ocomp laws (pathTail Ch a U) (otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty))))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp)
          (by simp)
          (otensor laws (oid laws [R.dual (base a)])
            (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
              (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
              (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))))) =
      ocomp laws (ocomp laws (otensor laws (nestMul laws base U) (oid laws [R.dual (base a)]))
          (ocast R (u' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
            (v' := (R.nflat base U ++ R.nflat base U) ++ [R.dual (base a)]) rfl (by simp)
            (ocomp laws (otensor laws (W.pathChart Ch U) (pathTail Ch a U))
              (ocast R (u' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
                (v' := W.wword (U.map Ch.ty) ++ ([R.dual (base a)] ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
                (otensor laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))
                  (oid laws (W.wword (U.map Ch.ty))))))))
        (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
          (v' := [R.dual (base a)] ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp) (by simp)
          (otensor laws (ocomp laws (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty))))
              (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ W.word (Ch.ty a))
                (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ W.wword (U.map Ch.ty)) (by simp) (by simp)
                (otensor laws (oid laws [R.dual (base a)])
                  (ocast R (u' := W.wword (U.map Ch.ty) ++ W.word (Ch.ty a))
                    (v' := W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) (by simp [wword]) (by simp [wword])
                    (W.moveLeftW (Ch.ty a) (U.map Ch.ty) []))))) (oid laws (W.wword (U.map Ch.ty))))) := by
  have hm := obimod_mulWord hW (U.map Ch.ty)
  have hρ := obimod_dualAct (W := W) hC a
  have eρm : otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty)) =
      ocomp laws (otensor laws (oid laws [R.dual (base a)]) (W.mulWord (U.map Ch.ty)))
        (otensor laws (W.dualAct Ch a) (oid laws (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hρ hm, ocomp_oid_left laws _ hρ.1, ocomp_oid_right]
  rw [eρm, ocomp_assoc laws (pathTail Ch a U), ← ocomp_assoc laws (ocomp laws (pathTail Ch a U) _),
      dualAct_moveLeftW hW a U, ← ocomp_assoc laws (pathTail Ch a U), mulWord_dualAct_proj hW hC a U,
      ocomp_assoc laws (pathTail Ch a U), pathTail_mulWord hW hC a U ih]

/-- **The chart of `a U` after the product of the whole algebra**: the middle of the chart after the action on the
dual letter beside the product of the rest, after the moved letter, behind the chart of the first factor. -/
theorem pathChart_mul_left (a : Fin p) (U : List (Fin p)) :
    HEq (ocomp laws (W.pathChart Ch (a :: U)) (W.mulWord (Ch.ty a :: U.map Ch.ty)))
      (ocomp laws (otensor laws (oid laws [base a])
          (ocomp laws (pathTail Ch a U) (otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty)))))
        (ocomp laws (otensor laws (oid laws [base a])
            (ocast R (u' := ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
              (v' := ([R.dual (base a)] ++ W.word (Ch.ty a)) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty)))
              (by simp) (by simp)
              (otensor laws (oid laws [R.dual (base a)])
                (ocast R (u' := W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
                  (v' := W.word (Ch.ty a) ++ (W.wword (U.map Ch.ty) ++ W.wword (U.map Ch.ty))) (by simp [wword])
                  (by simp [wword]) (W.moveLeftW (Ch.ty a) (U.map Ch.ty) (U.map Ch.ty))))))
          (ocast R (u' := (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))
            (v' := [base a] ++
              (([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))) (by simp)
            (by simp)
            (otensor laws (Ch.chart a)
              (oid laws (W.wword (U.map Ch.ty) ++ (W.word (Ch.ty a) ++ W.wword (U.map Ch.ty)))))))) := by
  rw [WholeLifts.mulWord, ocomp_assoc laws (W.pathChart Ch (a :: U))]
  refine (heq_ocomp rfl rfl (by simp [nflat_cons]) (pathChart_mul_left_core hW hC a U) HEq.rfl).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  exact heq_ocomp (by simp [wword]) rfl rfl HEq.rfl (chart_proj_moveLeft hW hC a U)

/-- **The product chart of `a U` from the product chart of `U`.** -/
theorem pathChart_mul_cons (a : Fin p) (U : List (Fin p))
    (ih : ocomp laws (W.pathChart Ch U) (W.mulWord (U.map Ch.ty)) = ocomp laws (nestMul laws base U)
      (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))) :
    ocomp laws (W.pathChart Ch (a :: U)) (W.mulWord ((a :: U).map Ch.ty)) =
      ocomp laws (nestMul laws base (a :: U)) (otensor laws (W.pathChart Ch (a :: U)) (W.pathChart Ch (a :: U))) := by
  have hB : R.OBimod laws (ocomp laws (pathTail Ch a U) (otensor laws (W.dualAct Ch a) (W.mulWord (U.map Ch.ty)))) :=
      obimod_ocomp (obimod_pathTail hW hC a U) (obimod_otensor (obimod_dualAct hC a) (obimod_mulWord hW _))
  apply eq_of_heq
  refine (pathChart_mul_left hW hC a U).trans ?_
  rw [ocomp_assoc laws (otensor laws (oid laws [base a]) _), ← WholeLifts.otensor_oid_ocomp _ _ _ hB,
      pathChart_mul_bracket hW hC a U ih]
  exact ((pathChart_mul_right hW hC a U).trans
      (heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl (pathChart_mul_right_tail hW hC a U)) HEq.rfl)).symm

omit hW hC in
/-- The product chart of the empty path. -/
theorem pathChart_mul_nil :
    ocomp laws (W.pathChart Ch []) (W.mulWord (([] : List (Fin p)).map Ch.ty)) =
      ocomp laws (nestMul laws base []) (otensor laws (W.pathChart Ch []) (W.pathChart Ch [])) := by
  have hN : HEq (nestMul laws base ([] : List (Fin p))) (oid laws ([] : List (Fin R.letters))) := by
    unfold nestMul
    refine (heq_ocast _ _ _).trans ?_
    show HEq (otensor laws (oid laws []) (otensor laws (oid laws []) (oid laws []))) _
    rw [otensor_oid_oid, otensor_oid_oid]
    exact heq_oid (by simp)
  have h0 : HEq (W.pathChart Ch ([] : List (Fin p))) (oid laws ([] : List (Fin R.letters))) := HEq.rfl
  apply eq_of_heq
  show HEq (ocomp laws (oid laws []) (oid laws [])) _
  rw [ocomp_oid_right]
  refine HEq.symm ((heq_ocomp (u' := []) (v' := []) (w' := []) (by simp [wword]) (by simp [nflat, revDual])
        (by simp [nflat, revDual]) hN
        ((heq_otensor (u₂ := []) (v₂ := []) (u₂' := []) (v₂' := []) (by simp [wword]) (by simp [nflat, revDual])
            (by simp [wword]) (by simp [nflat, revDual]) h0 h0).trans
          ((heq_of_eq (otensor_oid_oid laws [] [])).trans (heq_oid (by simp))))).trans ?_)
  rw [ocomp_oid_right]

/-- **The product chart of a path** (Section 15): the chart of a path after the product of the whole algebra of the
path is the composition of the bent charts, `P_U m_U = ν_U (P_U ⊗ P_U)`. -/
theorem pathChart_mul :
    ∀ U : List (Fin p), ocomp laws (W.pathChart Ch U) (W.mulWord (U.map Ch.ty)) =
      ocomp laws (nestMul laws base U) (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))
  | [] => pathChart_mul_nil
  | a :: U => pathChart_mul_cons hW hC a U (pathChart_mul U)

omit hW hC in
/-- The action of a state is the bend of its chart. -/
theorem heq_act_bendMap (U : List (Fin p)) (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    HEq (W.act Ch U x) (bendMap laws (U.map base) (ocomp laws (W.pathChart Ch U) x)) := by
  unfold WholeLifts.act
  exact (heq_ocast _ _ _).trans HEq.rfl

/-- **The chart of the product of two states** is the composition of the bent charts of the states, for a right-linear
first state. -/
theorem pathChart_stateMul_of_olin (U : List (Fin p))
    {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OLin laws x) :
    HEq (ocomp laws (W.pathChart Ch U) (W.stateMul (U.map Ch.ty) x y))
      (ocomp laws (nestMul laws base U)
        (otensor laws (ocomp laws (W.pathChart Ch U) x) (ocomp laws (W.pathChart Ch U) y))) := by
  have hP := obimod_pathChart hW hC U
  unfold WholeLifts.stateMul
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  rw [pathChart_mul hW hC U]
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  exact heq_ocomp (by simp) rfl rfl HEq.rfl (heq_of_eq (otensor_ocomp laws _ _ _ _ hx hP.2.1))

/-- **The product of two right-linear states acts as the composite of their actions** (Lemma 15.24, the elements at a
cut): `act_U (m_U (x ⊗ y)) = act_U x ∘ act_U y`. -/
theorem act_stateMul_of_olin (U : List (Fin p))
    {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OLin laws x) (hy : R.OLin laws y) :
    W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y) := by
  have hP := obimod_pathChart hW hC U
  apply eq_of_heq
  refine (heq_act_bendMap U _).trans ?_
  refine (heq_bendMap rfl (pathChart_stateMul_of_olin hW hC U hx)).trans ?_
  refine (bendMap_nest_of_olin (U.map base) ⟨R.leftLinear_compNode laws hP.1 x, olin_ocomp hP.2.2 hx⟩
    (olin_ocomp hP.2.2 hy)).trans ?_
  exact heq_ocomp rfl rfl (by simp) (heq_act_bendMap U x).symm ((heq_ocast _ _ _).trans (heq_act_bendMap U y).symm)

/-- **The action of the product of two states is the composition of their actions** (for Lemma 15.23):
`act_U (m_U (x ⊗ y)) = act_U x ∘ act_U y`. -/
theorem act_stateMul (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x)
    (hy : R.OBimod laws y) :
    W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y) :=
  act_stateMul_of_olin hW hC U hx.2.2 hy.2.2

end Product

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
