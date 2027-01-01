module

public import SymPlGH.Paper.Section14PlusWrapChooseAct
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# Lemma 14.36 at the table of `D⁺`: the choice of a wrap by a fold over its letters

The map of the codes of the directions of a wrap is computed letter by letter, from the outside in (Rule 2 applied
once for each letter, Lemma 14.51): a state (the lift and the station at the letter) passed from the outside in by
`next`, and the map of the codes composed with the step `step a s` of each letter `a` at its state `s`. The pair of
the state and the composite is updated along the list of the letters (`plusWrapFoldUpd`); after the list it is the
state at the inside and the run of the recursion threaded through the letters (`plusWrapFold_foldl`). As the states
and the maps of the codes are finitely many, the fold is a program with a constant cap (`plusWrapFoldP`,
`plusWrapFoldP_run`), and so is the choice `(H, f)` read off its result (`plusWrapFoldChooseP_run`).

The step of a code at a letter is the code of the direction of the image of its direction under the map `Ωl a s` of
the letter, keeping the top part (`plusDirStepCode`). Where the directions met along the letters are among the
directions, the run of the recursion is the code of the steps of the directions under the maps of the letters
(`threadRun_dirSteps_of`, `plusDirStepCode_run_dir`), and the map has the hypothesis `hact`
(`plusWrap_hact_of_fold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)
open SymPlGH.Record.Direct (finTypeBits finTypeBits_size_le)

/-! ## The fold over the letters -/

section Fold

variable {A S : Type} {nD : ℕ} (next : A → S → S) (step : A → S → Fin nD → Fin nD)

/-- **One letter of the fold**: the state moved by the letter, the map of the codes composed with the step of the
letter at the state. -/
def plusWrapFoldUpd (st : S × (Fin nD → Fin nD)) (a : A) : S × (Fin nD → Fin nD) :=
  (next a st.1, st.2 ∘ step a st.1)

/-- **The fold over the letters is the state at the inside and the run of the recursion threaded through them.** -/
theorem plusWrapFold_foldl : ∀ (l : List A) (s : S) (F : Fin nD → Fin nD),
    l.foldl (plusWrapFoldUpd next step) (s, F) = (threadNext next l s, F ∘ threadRun next step l s)
  | [], _, _ => rfl
  | a :: l, s, F => by
      rw [List.foldl_cons, plusWrapFoldUpd, plusWrapFold_foldl l (next a s) (F ∘ step a s)]
      rfl

variable [Fintype A] [Fintype S] {Q : Type} {eQ : BitEncoding Q}
  (lettersP : Program Q (List A) eQ (listBitEncoding (finTypeBits A))) (initP : Program Q S eQ (finTypeBits S))
  (sR : S) {r' : ℕ} (outF : S × (Fin nD → Fin nD) → Fin r')

/-- The program of one letter of the fold, on the finite set of the pairs. -/
def plusWrapFoldClientP : Program ((S × (Fin nD → Fin nD)) × A) (S × (Fin nD → Fin nD))
    (prodBitEncoding (finTypeBits (S × (Fin nD → Fin nD))) (finTypeBits A)) (finTypeBits (S × (Fin nD → Fin nD))) :=
  ofFiniteDomain _ _ (fun p => plusWrapFoldUpd next step p.1 p.2)

/-- **The program of the fold over the letters**: from the state `initP` and the identity map, the fold of the
letters `lettersP`, with the cap of the finitely many pairs, then `outF` at the result. -/
def plusWrapFoldP : Program Q (Fin r') eQ (finBitEncoding r') :=
  (ofFiniteDomain (finTypeBits (S × (Fin nD → Fin nD))) (finBitEncoding r') outF).comp
    ((boundedFold (finTypeBits (S × (Fin nD → Fin nD))) (finTypeBits A) (plusWrapFoldClientP next step) (sR, id)
        (finBitEncodingUniformBound (Fintype.card (S × (Fin nD → Fin nD)))) 0).comp
      (((ofFiniteDomain (finTypeBits S) (finTypeBits (S × (Fin nD → Fin nD))) (fun s => (s, id))).comp initP).fanout
        lettersP))

/-- **The program of the fold prints `outF` at the state at the inside and the run of the recursion** threaded
through the letters from the state `initP`. -/
theorem plusWrapFoldP_run (q : Q) :
    (plusWrapFoldP next step lettersP initP sR outF).run q =
      outF (threadNext next (lettersP.run q) (initP.run q), threadRun next step (lettersP.run q) (initP.run q)) := by
  unfold plusWrapFoldP
  rw [Program.comp_run, Program.comp_run, Program.fanout_run, Program.comp_run, ofFiniteDomain_run,
    boundedFold_run _ _ _ _ _ _ _ _ (fun _ _ _ => by rw [pow_zero, mul_one]; exact finTypeBits_size_le _ _)]
  simp only [plusWrapFoldClientP, ofFiniteDomain_run]
  rw [plusWrapFold_foldl next step]
  rfl

variable {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * nD ^ nD ≤ r') (clOf : S → Cls)

/-- **The choice of a wrap by the fold over its letters**: the station read off the state at the inside and the map
of the codes the run of the recursion. -/
def plusWrapFoldChooseP : Program Q (Fin r') eQ (finBitEncoding r') :=
  plusWrapFoldP next step lettersP initP sR (fun st => plusWrapChoiceOf hrC (clOf st.1) st.2)

/-- **The choice by the fold is `(H, f)`** with `H` the station of the state at the inside and `f` the run of the
recursion threaded through the letters. -/
theorem plusWrapFoldChooseP_run (q : Q) :
    (plusWrapFoldChooseP next step lettersP initP sR hrC clOf).run q =
      plusWrapChoiceOf hrC (clOf (threadNext next (lettersP.run q) (initP.run q)))
        (threadRun next step (lettersP.run q) (initP.run q)) :=
  plusWrapFoldP_run next step lettersP initP sR _ q

end Fold

/-! ## The directions along the letters, where they are among the directions -/

section Along

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {α S Δ : Type*} {next : α → S → S}
  {Ωl : α → S → V →ₗ[K] V} {step : α → S → Δ → Δ}

/-- **The run of the recursion is the steps of the directions where the directions met are in a set** `inR`: when a
step at a letter is the step of the direction under the map of the letter wherever that step is in `inR`, and the
steps of the directions under the maps of every tail of the letters are in `inR`, the direction of the run is the
steps of the maps of the letters at the direction of the datum at the inside. -/
theorem threadRun_dirSteps_of (dirOf : Δ → V) (inR : V → Prop)
    (hstep : ∀ x s d, inR (dirStep K (Ωl x s) (dirOf d)) → dirOf (step x s d) = dirStep K (Ωl x s) (dirOf d)) :
    ∀ (l : List α) (s : S) (d : Δ), (∀ j < l.length, inR (dirSteps K ((threadMaps next Ωl l s).drop j) (dirOf d))) →
      dirOf (threadRun next step l s d) = dirSteps K (threadMaps next Ωl l s) (dirOf d)
  | [], _, _, _ => rfl
  | x :: xs, s, d, h => by
      have ih := threadRun_dirSteps_of dirOf inR hstep xs (next x s) d (fun j hj => by
        have := h (j + 1) (by simp only [List.length_cons]; omega)
        simpa only [threadMaps, List.drop_succ_cons] using this)
      have h0 := h 0 (by simp)
      simp only [List.drop_zero, threadMaps, dirSteps, List.foldr_cons] at h0
      simp only [threadRun, threadMaps, dirSteps, List.foldr_cons]
      rw [hstep x s _ (by rw [ih]; exact h0), ih]
      rfl

end Along

/-! ## The step of the codes of the directions at a letter -/

section Table

attribute [local instance] Classical.propDecidable

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP)
  (hR : 0 < nR) (dirs : Fin nR → V) (tops : Fin nP → P) {A S : Type} (Ωl : A → S → V →ₗ[K] V)

/-- The quotient part of a pair. -/
theorem plusFinProd_divNat {m n : ℕ} (p : Fin m × Fin n) : (finProdFinEquiv p).divNat = p.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)

/-- The remainder part of a pair. -/
theorem plusFinProd_modNat {m n : ℕ} (p : Fin m × Fin n) : (finProdFinEquiv p).modNat = p.2 :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)

/-- **The step of a code of a direction at a letter**: the direction part moved to the index of the direction of the
image under the map of the letter, when it is one of the directions (kept otherwise), the top part kept. -/
def plusDirStepCode (a : A) (s : S) (d : Fin (nR * nP)) : Fin (nR * nP) :=
  finProdFinEquiv ((if h : ∃ k', dirs k' = dirStep K (Ωl a s) (dirs d.divNat) then Classical.choose h
    else d.divNat), d.modNat)

/-- The direction of a code of a direction is the direction at the quotient by `nP`. -/
theorem plusCodeDir_castLE (d : Fin (nR * nP)) :
    plusCodeDir hP hR dirs (Fin.castLE hD d) = dirs d.divNat := by
  unfold plusCodeDir
  congr 1
  ext
  simp only [Fin.val_castLE, Nat.mod_eq_of_lt d.isLt, Fin.coe_divNat]

/-- The top part of a code of a direction is the top label at the remainder by `nP`. -/
theorem plusCodeTop_castLE (d : Fin (nR * nP)) :
    plusCodeTop hP tops (Fin.castLE hD d) = tops d.modNat := by
  unfold plusCodeTop
  congr 1

/-- **The step of a code moves its direction by the map of the letter** where the image direction is among the
directions. -/
theorem plusDirStepCode_dir (a : A) (s : S) (d : Fin (nR * nP))
    (hin : dirStep K (Ωl a s) (plusCodeDir hP hR dirs (Fin.castLE hD d)) ∈ Set.range dirs) :
    plusCodeDir hP hR dirs (Fin.castLE hD (plusDirStepCode dirs Ωl a s d)) =
      dirStep K (Ωl a s) (plusCodeDir hP hR dirs (Fin.castLE hD d)) := by
  rw [plusCodeDir_castLE hD hP hR] at hin ⊢
  rw [plusCodeDir_castLE hD hP hR]
  have h : ∃ k', dirs k' = dirStep K (Ωl a s) (dirs d.divNat) := hin
  unfold plusDirStepCode
  rw [plusFinProd_divNat]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **The step of a code keeps its top part.** -/
theorem plusDirStepCode_top (a : A) (s : S) (d : Fin (nR * nP)) :
    plusCodeTop hP tops (Fin.castLE hD (plusDirStepCode dirs Ωl a s d)) = plusCodeTop hP tops (Fin.castLE hD d) := by
  rw [plusCodeTop_castLE hD hP, plusCodeTop_castLE hD hP]
  unfold plusDirStepCode
  rw [plusFinProd_modNat]

variable {next : A → S → S}

/-- **The run of the recursion of the steps of the codes is the code of the steps of the directions** (Rule 2 applied
once for each letter, computed on the codes): where the steps of the direction of `e` under the maps of every tail of
the letters are among the directions, the direction of the run is the steps of the maps of the letters at the
direction of `e`; the top part is kept. -/
theorem plusDirStepCode_run_dir (l : List A) (s : S) (e : Fin (nR * nP))
    (hclose : ∀ j < l.length,
      dirSteps K ((threadMaps next Ωl l s).drop j) (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs) :
    plusCodeDir hP hR dirs (Fin.castLE hD (threadRun next (plusDirStepCode dirs Ωl) l s e)) =
        dirSteps K (threadMaps next Ωl l s) (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∧
      plusCodeTop hP tops (Fin.castLE hD (threadRun next (plusDirStepCode dirs Ωl) l s e)) =
        plusCodeTop hP tops (Fin.castLE hD e) :=
  ⟨threadRun_dirSteps_of (fun d => plusCodeDir hP hR dirs (Fin.castLE hD d)) (· ∈ Set.range dirs)
      (fun x s d hin => plusDirStepCode_dir hD hP hR dirs Ωl x s d hin) l s e hclose,
    threadRun_top (fun d => plusCodeTop hP tops (Fin.castLE hD d))
      (fun x s d => plusDirStepCode_top hD hP dirs tops Ωl x s d) l s e⟩

/-- **The map of the fold has the hypothesis `hact`** (Rule 2 for a wrap by several letters, Lemma 14.51): when the
directions are lines, the value `vw` of the wrap is a nonzero multiple of the composite of the maps of the letters at
the value `vi` of the wrapped disc and does not vanish, its top `kw` is the top `ki` of the wrapped disc, and at every
code of a direction of `vi` the steps along every tail of the letters stay among the directions, the map of the codes
computed by the fold carries every code of a direction of `vi` with top part `ki` to a code whose direction `vw` is a
nonzero multiple of, with top part `kw`. -/
theorem plusWrap_hact_of_fold (hline : ∀ k, lineDir K (dirs k) = dirs k) (l : List A) (s : S) (vw vi : V) (kw ki : P)
    (hΩ : ∃ c : K, c ≠ 0 ∧ vw = c • linComp (threadMaps next Ωl l s) vi) (hvw : vw ≠ 0) (hk : kw = ki)
    (hclose : ∀ e : Fin (nR * nP), (∃ a : K, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      ∀ j < l.length,
        dirSteps K ((threadMaps next Ωl l s).drop j) (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs) :
    ∀ e : Fin (nR * nP), (∃ a : K, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : K, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD (threadRun next (plusDirStepCode dirs Ωl) l s e))) ∧
        plusCodeTop hP tops (Fin.castLE hD (threadRun next (plusDirStepCode dirs Ωl) l s e)) = kw := by
  refine plusWrap_hact_of_dirs hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) (linComp (threadMaps next Ωl l s))
    _ vw vi kw ki hΩ hvw (fun e he hte => ?_)
  obtain ⟨h1, h2⟩ := plusDirStepCode_run_dir hD hP hR dirs tops Ωl l s e (hclose e he)
  refine ⟨?_, by rw [h2, hte, hk]⟩
  rw [h1, lineDir_linComp, plusCodeDir_castLE hD hP hR, hline]

end Table

/-! ## The step at the top part of the code -/

section TableTop

attribute [local instance] Classical.propDecidable

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP)
  (hR : 0 < nR) (dirs : Fin nR → V) (tops : Fin nP → P) {A S : Type} (Ωt : A → S → Fin nP → V →ₗ[K] V)

/-- **The step of a code at a letter, with the map of the letter read at the top part of the code**: the map `Ωt a s g`
at the top part `g` of the code (the top label of the regrouped inner disc of the letter is the top of the code). -/
def plusDirStepCodeT (a : A) (s : S) (d : Fin (nR * nP)) : Fin (nR * nP) :=
  plusDirStepCode dirs (fun a s => Ωt a s d.modNat) a s d

theorem plusDirStepCodeT_modNat (a : A) (s : S) (d : Fin (nR * nP)) :
    (plusDirStepCodeT dirs Ωt a s d).modNat = d.modNat := by
  unfold plusDirStepCodeT plusDirStepCode
  rw [plusFinProd_modNat]

variable {next : A → S → S}

/-- The run of the steps at the top part keeps the top part. -/
theorem threadRun_stepT_modNat (l : List A) (s : S) (d : Fin (nR * nP)) :
    (threadRun next (plusDirStepCodeT dirs Ωt) l s d).modNat = d.modNat :=
  threadRun_top (fun d => d.modNat) (fun a s d => plusDirStepCodeT_modNat dirs Ωt a s d) l s d

/-- **The run of the steps at the top part is the run of the steps at the maps read at the top part `g` of the
datum.** -/
theorem threadRun_stepT_eq (g : Fin nP) : ∀ (l : List A) (s : S) (d : Fin (nR * nP)), d.modNat = g →
    threadRun next (plusDirStepCodeT dirs Ωt) l s d = threadRun next (plusDirStepCode dirs (fun a s => Ωt a s g)) l s d
  | [], _, _, _ => rfl
  | a :: l, s, d, hd => by
      simp only [threadRun]
      rw [← threadRun_stepT_eq g l (next a s) d hd]
      have hm := threadRun_stepT_modNat (next := next) dirs Ωt l (next a s) d
      generalize threadRun next (plusDirStepCodeT dirs Ωt) l (next a s) d = y at hm ⊢
      show plusDirStepCode dirs (fun a s => Ωt a s y.modNat) a s y = _
      rw [hm, hd]

/-- **The map of the fold at the top part has the hypothesis `hact`**: as `plusWrap_hact_of_fold`, the maps of the
letters read at the top part of the code of the direction of `vi` (with the top `ki`). -/
theorem plusWrap_hact_of_foldT (hline : ∀ k, lineDir K (dirs k) = dirs k) (l : List A) (s : S) (vw vi : V) (kw ki : P)
    (hvw : vw ≠ 0) (hk : kw = ki)
    (hΩ : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      ∃ c : K, c ≠ 0 ∧ vw = c • linComp (threadMaps next (fun a s => Ωt a s e.modNat) l s) vi)
    (hclose : ∀ e : Fin (nR * nP), (∃ a : K, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < l.length,
        dirSteps K ((threadMaps next (fun a s => Ωt a s e.modNat) l s).drop j)
          (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs) :
    ∀ e : Fin (nR * nP), (∃ a : K, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : K, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD (threadRun next (plusDirStepCodeT dirs Ωt) l s e))) ∧
        plusCodeTop hP tops (Fin.castLE hD (threadRun next (plusDirStepCodeT dirs Ωt) l s e)) = kw := by
  intro e he hte
  rw [threadRun_stepT_eq dirs Ωt e.modNat l s e rfl]
  obtain ⟨h1, h2⟩ := plusDirStepCode_run_dir hD hP hR dirs tops (fun a s => Ωt a s e.modNat) l s e (hclose e he hte)
  refine ⟨?_, by rw [h2, hte, hk]⟩
  obtain ⟨c, hc, hv⟩ := hΩ e hte
  obtain ⟨a, ha, hvi⟩ := he
  have hw : vw = (c * a) • linComp (threadMaps next (fun a s => Ωt a s e.modNat) l s)
      (plusCodeDir hP hR dirs (Fin.castLE hD e)) := by
    rw [hv, hvi, map_smul, smul_smul]
  have hne : linComp (threadMaps next (fun a s => Ωt a s e.modNat) l s) (plusCodeDir hP hR dirs (Fin.castLE hD e)) ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hw
    exact hvw hw
  obtain ⟨b, hb, hL⟩ := lineDir_spec (K := K) hne
  refine ⟨c * a * b, mul_ne_zero (mul_ne_zero hc ha) hb, ?_⟩
  rw [hw, hL, h1, lineDir_linComp, plusCodeDir_castLE hD hP hR, hline, smul_smul]

end TableTop

end SymPlGH.Paper.Section14Record
