module

public import SymPlGH.Decision.Even.Open.EmissionCert

/-!
# The folded emission at a hub of the shore `R`

Lemma 14.11 (the unshaded leaf with repeated host, in the exchanged case: the corner law with `Q`, the same
scalar trace identity by cyclicity and the `R` diagonal test at an `R` hub) and Theorem 42.1. At a
hub of the shore `R` the passage of the loop is that of `R`: the vacuum `ω_A` of the bank of
`L` is transparent for it and is fed into `J`, and the current `B` of the bank of `R` is emitted, its leg bent onto a
last leg of the dual letter (`emittedStateR`). The emitted states are plane maps (`EmissionPlaneR`): at a passing
certificate the emitted state is the reading of the generated state `c (J ⊗ 1)(1_B ⊗ ω_A ⊗ 1)(coev_B)`
(`emissionPlaneR_cert`); without remainders every state is plane (`emissionPlaneR_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-- **The emitted state of a term at a hub of the shore `R`** (Lemma 14.11, the `R` diagonal test): on the word `Y`
followed by the dual of the `R` current, the value at `y ++ n` is `c · Σ_a J(y, n ++ a) ω_A(a)`; without an `R`
current there is no last leg. -/
def emittedStateR (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (Y : Word) (τ : NFTerm) (c : ℂ) (l : List ℕ) : ℂ :=
  c * sumOver dim τ.A.toList fun a => τ.J (l.take Y.length) (l.drop Y.length ++ a) * vacProd vac τ.A.toList a

/-- **The emitted states at a hub of the shore `R` are plane maps**: for every term `J(ω_B ⊗ ω_A)` of the normal form
on a word `Y`, with `J` generated and the vacua of the banks, and every constant `c`, the emitted state on `Y` followed
by the dual of the `R` current is a member. -/
def EmissionPlaneR (dim : ℕ → ℕ) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (PM : SymPlGH.Decision.Even.PlaneMaps dim ℂ) : Prop :=
  ∀ (Y : Word) (τ : NFTerm), GenMap τ.word Y τ.J → (∀ M ∈ τ.B, bank true M) → (∀ N ∈ τ.A, bank false N) →
    ∀ c : ℂ, PM.mem (Y ++ τ.B.toList.map fun N => (N.1, !N.2)) (emittedStateR dim vac Y τ c)

section Cert

variable {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- **The emitted states at an `R` hub are plane at a certificate without remainders**: every state is plane there. -/
theorem emissionPlaneR_zero (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (ha : (evenAug s (Cert.layOf s)).ActionChecks A) (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    EmissionPlaneR (Cert.rolesOf s).dim (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (ScalarMap (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim) (planeZero hv hlits hex ha hs hok h0) :=
  fun _ _ _ _ _ _ _ _ => genScalar_any _ (Shape.slotModel_trivFlat ha hs hok.nsym) _

/-- **The emitted states at an `R` hub are plane at a certificate with remainders** (Lemma 14.11, the `R` diagonal
test): the emitted state of a term `J(ω_B ⊗ ω_A)` is the reading of the generated state
`c (J ⊗ 1)(1_B ⊗ ω_A ⊗ 1)(coev_B)`. -/
theorem emissionPlaneR_cert (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (ha : (evenAug s (Cert.layOf s)).ActionChecks A) (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    EmissionPlaneR (Cert.rolesOf s).dim (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (RGenMap (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).d (Shape.slotModel ha).r
        (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
        (Shape.slotModel ha).slotDt.G)
      (planeOf hv hlits hex ha hD hl hs hok hpos) := by
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hvP := Cert.evenValid_moreP_of_moreG hvG
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP hvP))
  have hPc := Cert.pcLaws_of_moreP hvP hlits hex
  have hlt : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → (Cert.pRolesOf s).rem a < s.nrem :=
    fun a ha' => (hPc.rem a.1 ha' a.2).1
  have hrem : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length →
      (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a).val = (Cert.pRolesOf s).rem a :=
    fun a ha' => certRemF_val (hlt a ha')
  have hdim : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length →
      s.dim ((Cert.pRolesOf s).rem a) = (Cert.rolesOf s).dim a.1 :=
    fun a ha' => (hPc.rem a.1 ha' a.2).2
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  have hOG := Cert.ogLaws_of_moreG hvG hlits hex
  have hnd := (Cert.complLaws_of_moreQ hv hlits hex).curLetters
  have NL := cert_nf_laws (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) hrem hlt hdim hD hl ht hok.nsym hok.kdim
    (Cert.roleLaws_of_moreT hvT hlits hex) (Cert.bankLaws_of_moreT hvT hlits hex).1 (bankOK_of_moreT hvT hex) hOG hnd
  intro Y τ hJ _ hA c₀
  -- the vacuum of `A` as a generated map from the empty word
  have hω : RGenMap (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).d (Shape.slotModel ha).r
      (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
      (Shape.slotModel ha).slotDt.G [] τ.A.toList
      (fun w _ => vacProd (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A)) τ.A.toList w) := by
    cases hAτ : τ.A with
    | none =>
      refine NL.gen_congr (NL.gen_id []) fun y x hy hx => ?_
      obtain rfl := valid_nil hy
      obtain rfl := valid_nil hx
      simp [vacProd]
    | some M =>
      obtain ⟨m, hm, -, rfl⟩ := hA M (Option.mem_def.2 hAτ)
      refine RGenMap.congr (rGenMap_of_catGens (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) hrem hlt hdim hD hl
        ht hok.nsym hok.kdim (X := []) (Y := Cert.curWord m) (hOG.vac m hm)) fun y x hy hx => ?_
      obtain rfl := valid_nil hx
      obtain ⟨a, rfl, -⟩ := valid_single hy
      show (evenAug s (Cert.layOf s)).mat A m.2.2.1 (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim [m.2.1]) [a])
          (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim []) []) =
        certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A) m.2.1 a * 1
      rw [flatOf_nil, flatOf_single, mul_one, certVac_of_mem hnd _ hm a]
  cases hBτ : τ.B with
  | none =>
    have hw0 : τ.word = τ.A.toList := by simp [NFTerm.word, hBτ]
    have hJ' := NFLaws.gen_cast (d := certData (Cert.layOf s) (Shape.slotModel ha) (Shape.slotModel ha).slotDt
      (Cert.rolesOf s) (Cert.bankRolesOf s) (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos)) hJ hw0 rfl
    have hgs := genState_of_rGenMap (NL.gen_smul c₀ (NL.gen_comp hω hJ'))
    show GenState _ _ _ _ _ _ (Y ++ []) _
    refine (hgs.cast' (List.append_nil Y).symm).ext' fun l hl => ?_
    have hlen : l.length = Y.length := by simpa using hl.length_eq.symm
    show c₀ * sumOver _ τ.A.toList (fun m => τ.J l m * vacProd _ τ.A.toList m) =
      c₀ * sumOver _ τ.A.toList (fun a => τ.J (l.take Y.length) (l.drop Y.length ++ a) * vacProd _ τ.A.toList a)
    rw [List.take_of_length_le (le_of_eq hlen), List.drop_of_length_le (le_of_eq hlen)]
    simp only [List.nil_append]
  | some N =>
    obtain ⟨Jc, hJc, hJcv⟩ := NL.gen_cup N
    have hT := NFLaws.gen_cast (d := certData (Cert.layOf s) (Shape.slotModel ha) (Shape.slotModel ha).slotDt
      (Cert.rolesOf s) (Cert.bankRolesOf s) (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos))
      (NL.gen_tensor (NL.gen_id [N]) (NL.gen_tensor hω (NL.gen_id [(N.1, !N.2)])))
      (by simp : [N] ++ ([] ++ [(N.1, !N.2)]) = [N, (N.1, !N.2)]) rfl
    have hf₂ := NFLaws.gen_cast (d := certData (Cert.layOf s) (Shape.slotModel ha) (Shape.slotModel ha).slotDt
      (Cert.rolesOf s) (Cert.bankRolesOf s) (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos))
      (NL.gen_tensor hJ (NL.gen_id [(N.1, !N.2)]))
      (by simp [NFTerm.word, hBτ] : τ.word ++ [(N.1, !N.2)] = [N] ++ (τ.A.toList ++ [(N.1, !N.2)])) rfl
    have hgs := genState_of_rGenMap (NL.gen_smul c₀ (NL.gen_comp (NL.gen_comp hJc hT) hf₂))
    show GenState _ _ _ _ _ _ (Y ++ [(N.1, !N.2)]) _
    refine hgs.ext' fun l hl => ?_
    have hr : Valid (Cert.rolesOf s).dim [(N.1, !N.2)] (l.drop Y.length) := hl.drop_append
    obtain ⟨n, hrn, hn⟩ := valid_single hr
    have hw : τ.word = [N] ++ τ.A.toList := by simp [NFTerm.word, hBτ]
    have hn' : Valid (Cert.rolesOf s).dim [N] [n] := List.Forall₂.cons hn List.Forall₂.nil
    have hnv : Valid (Cert.rolesOf s).dim [(N.1, !N.2)] [n] := List.Forall₂.cons hn List.Forall₂.nil
    set ω : List ℕ → ℂ := vacProd (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A)) τ.A.toList
      with hωd
    set F₁ : List ℕ → List ℕ → ℂ := compMap (Cert.rolesOf s).dim [N, (N.1, !N.2)] Jc
      (tensorMap [N] [N] idMap (tensorMap [] τ.A.toList (fun w _ => ω w) idMap)) with hF₁
    -- the inner map: the cup with the vacuum of `A` between its legs
    have inner : ∀ (x : ℕ) (a : List ℕ) (x' : ℕ), x < (Cert.rolesOf s).dim N.1 →
        Valid (Cert.rolesOf s).dim τ.A.toList a → x' < (Cert.rolesOf s).dim N.1 →
        F₁ ([x] ++ (a ++ [x'])) [] = (if x' = x then 1 else 0) * ω a := by
      intro x a x' hx ha hx'
      have la : a.length = τ.A.toList.length := (List.Forall₂.length_eq ha).symm
      simp only [hF₁, tensorMap, sumOver, List.length_singleton, List.length_nil, List.take_zero,
        List.drop_zero, List.singleton_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons]
      rw [List.take_left' la, List.drop_left' la]
      rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin ((Cert.rolesOf s).dim N.1)) (fun i _ hi => by
          have : ¬ [x] = [i.val] := fun e => hi (Fin.ext (List.singleton_inj.mp e).symm)
          simp [this]) (by simp)]
      rw [Finset.sum_eq_single (⟨x', hx'⟩ : Fin ((Cert.rolesOf s).dim (N.1, !N.2).1)) (fun i _ hi => by
          have : ¬ [x'] = [i.val] := fun e => hi (Fin.ext (List.singleton_inj.mp e).symm)
          simp [this]) (by simp)]
      rw [hJcv x x' hx hx']
      simp [idMap]
    have key : compMap (Cert.rolesOf s).dim ([N] ++ (τ.A.toList ++ [(N.1, !N.2)])) F₁
        (tensorMap τ.word Y τ.J idMap) l [] =
        sumOver (Cert.rolesOf s).dim τ.A.toList (fun a => τ.J (l.take Y.length) (l.drop Y.length ++ a) * ω a) := by
      simp only [compMap]
      rw [sumOver_append_words, hrn]
      refine (sumOver_congr _ _ fun b hb => ?_).trans (MagicBlocks.sumOver_delta _ [N] [n] hn'
        (fun b => sumOver (Cert.rolesOf s).dim τ.A.toList (fun a => τ.J (l.take Y.length) (b ++ a) * ω a)))
      obtain ⟨x, rfl, hx⟩ := valid_single hb
      rw [sumOver_append_words, ← sumOver_mul_left]
      refine sumOver_congr _ _ fun a ha => ?_
      have hba : Valid (Cert.rolesOf s).dim ([N] ++ τ.A.toList) ([x] ++ a) := nfValid_append hb ha
      refine (sumOver_congr _ _ fun b' hb' => ?_).trans (MagicBlocks.sumOver_delta _ [(N.1, !N.2)] [n] hnv
        (fun b' => (if [n] = [x] then (1 : ℂ) else 0) * (τ.J (l.take Y.length) ([x] ++ a) * ω a)))
      obtain ⟨x', rfl, hx'⟩ := valid_single hb'
      rw [inner x a x' hx ha hx', tensorMap, hw, ← List.append_assoc, nfTake_append hba, nfDrop_append hba, hrn]
      by_cases e₁ : n = x'
      · subst e₁
        by_cases e₂ : n = x
        · subst e₂; simp [idMap]
        · simp [idMap, e₂]
      · have e₁' : ¬ [n] = [x'] := fun e => e₁ (List.singleton_inj.mp e)
        simp [idMap, e₁']
    exact congrArg (fun z => c₀ * z) key

end Cert

end SymPlGH.Decision.Even.Open
