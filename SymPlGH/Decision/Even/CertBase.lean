module

public import SymPlGH.Decision.Even.CertMoreComp
public import SymPlGH.Decision.Even.CertMoreSound

/-!
# The dual cubes of the letters and the decoders based at the source one

Theorem 42.1, test 2 (only the cube of Section 14 with both crossings `s_1` is checked), with the visited decoders:
any host stem visit pushes down to these leaves by the derived product and
inclusion squares, and an H-packet word crosses its stem (Lemmas 14.9 and 14.20). The passages of a word based at the
source one satisfy the cube from the crossing at its first source to the crossing at the source one
(`wordCube_of_chain`) when every letter in both orientations has its cube. The cube of the letter in its own
orientation is in `RoleLaws`; the cube of the dual letter `(x, true)`, read through the passages of the dual letter
from the crossing at its last source to the crossing at its first source, is checked by the same identities on the dual
passages (`dualCubeIds`). The cube of every letter in both orientations from the crossing at the source one to itself,
the source-1 cube of Theorem 42.1 test 2 used by the moves at the crossing `s_1`, is checked by the same identities at
the crossing slot of the source one (`oneCubeIds`). The input word of every decoder is based at the source one
(`chainB`, a check of the roles). All are required by the further identities `baseOf`; their laws are `BaseLaws`
(`baseLaws_of`, `baseLaws_of_extra`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct Primrec

/-- **The source path of a table letter**: its first and last source. -/
def rolePath (R : EvenRoles) (x : ℕ) : ℕ × ℕ := ((R.letter x).2.2.2.2.2.1, (R.letter x).2.2.2.2.2.2)

/-- The end source of the walk of a word from the source `s` along the source paths, if it chains. -/
def chainEnd (lp : ℕ → ℕ × ℕ) (s : ℕ) (W : Word) : Option ℕ :=
  W.foldl (fun st a => st.bind fun t => if (letterPathOf lp a).1 = t then some (letterPathOf lp a).2 else none) (some s)

/-- **A word chains from the source `s` back to the source one.** -/
def chainB (lp : ℕ → ℕ × ℕ) (s : ℕ) (W : Word) : Bool := decide (chainEnd lp s W = some 1)

/-- Following letter paths from failure stays failed. -/
theorem chainEnd_none (lp : ℕ → ℕ × ℕ) : ∀ W : Word,
    W.foldl (fun st a => st.bind fun t => if (letterPathOf lp a).1 = t then some (letterPathOf lp a).2 else none)
      none = none
  | [] => rfl
  | _ :: W => chainEnd_none lp W

/-- A passing chain check gives a chain of letter paths. -/
theorem pathChain_of_chainB (lp : ℕ → ℕ × ℕ) : ∀ (W : Word) (s : ℕ), chainB lp s W = true → PathChain lp s W
  | [], s, h => by simpa [chainB, chainEnd, PathChain] using h
  | a :: W, s, h => by
    simp only [chainB, chainEnd, List.foldl_cons, Option.bind_some] at h
    by_cases ha : (letterPathOf lp a).1 = s
    · simp only [ha, ↓reduceIte] at h
      exact ⟨ha, pathChain_of_chainB lp W _ h⟩
    · simp only [ha, ↓reduceIte, chainEnd_none] at h
      cases h

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles)

/-- **The cube identities of the dual letters**: the cube of `(x, true)` through the dual passages, from the
crossing at the last source to the crossing at the first source. -/
def dualCubeIds : List (List MTok × List MTok) :=
  R.letters.flatMap fun e => cubeIds e.1 lay.P (uq s lay) (uqq s lay) e.2.2.1 e.2.2.2.2.1 (R.crossSlot e.2.2.2.2.2.2)
    (R.crossSlot e.2.2.2.2.2.1)

/-- **The source-1 cube identities of the letters** (Theorem 42.1, test 2, for each letter and its dual: only
the cube of Section 14 with both crossings `s_1` is checked): the cube of `(x, false)` and of
`(x, true)` from the crossing at the source one to itself. -/
def oneCubeIds : List (List MTok × List MTok) :=
  R.letters.flatMap fun e =>
    cubeIds e.1 lay.P (uq s lay) (uqq s lay) e.2.1 e.2.2.2.1 (R.crossSlot 1) (R.crossSlot 1) ++
      cubeIds e.1 lay.P (uq s lay) (uqq s lay) e.2.2.1 e.2.2.2.2.1 (R.crossSlot 1) (R.crossSlot 1)

/-- **The roles are well formed and every decoder is based at the source one.** -/
def baseOK : Bool := rolesOK s lay R && R.decoders.all fun D => chainB (rolePath R) 1 D.2.2.1

/-- **The further identities of the dual cubes, the source-1 cubes and the based decoders.** -/
def baseOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  if baseOK s lay (rolesOf s) then dualCubeIds s lay (rolesOf s) ++ oneCubeIds s lay (rolesOf s) else [badId]

variable (A : ℕ → FM)

/-- **The laws of the dual cubes, the source-1 cubes and the based decoders.** -/
structure BaseLaws : Prop where
  dualCube : ∀ x < R.letters.length, LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) (x, true)
    (sigmaR s lay A R (letterPathOf (rolePath R) (x, true)).1) (sigmaR s lay A R (letterPathOf (rolePath R) (x, true)).2)
  cube : ∀ a : Letter, a.1 < R.letters.length → LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) a
    (sigmaR s lay A R (letterPathOf (rolePath R) a).1) (sigmaR s lay A R (letterPathOf (rolePath R) a).2)
  based : ∀ D ∈ R.decoders, PathChain (rolePath R) 1 D.2.2.1
  cubeOne : ∀ a : Letter, a.1 < R.letters.length →
    LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) a (sigmaR s lay A R 1) (sigmaR s lay A R 1)

variable {s lay R A}

/-- **The laws of the dual cubes, the source-1 cubes and the based decoders from their identities**, with the laws
of the table. -/
theorem baseLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : baseOK s lay R = true)
    (hR : RoleLaws s lay A R)
    (h : ∀ e ∈ dualCubeIds s lay R ++ oneCubeIds s lay R,
      PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    BaseLaws s lay R A := by
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hro, hch⟩ := hok
  have hro' := hro
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hro'
  obtain ⟨⟨⟨⟨⟨hP, hlet⟩, -⟩, hC1⟩, -⟩, -⟩ := hro'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  have dual : ∀ x < R.letters.length, LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) (x, true)
      (sigmaR s lay A R (letterPathOf (rolePath R) (x, true)).1)
      (sigmaR s lay A R (letterPathOf (rolePath R) (x, true)).2) := by
    intro x hx
    obtain ⟨e, he, hxe⟩ : ∃ e ∈ R.letters, R.letter x = e := ⟨R.letters[x], List.getElem_mem hx, letter_eq hx⟩
    subst hxe
    obtain ⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, h4⟩, -⟩, hSa⟩, hSb⟩ := hlet _ he
    intro y x' k l i j hi hj
    exact cube_of_ids (d := (R.letter x).1) hP hu hv (L := (R.letter x).2.2.1) (R := (R.letter x).2.2.2.2.1)
      (slotSize_aug h2) (slotSize_aug h4) (slotSize_aug hSb) (slotSize_aug hSa)
      (fun e he' => h e (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, he, he'⟩))) y x' k l i j hi hj
  have one : ∀ a : Letter, a.1 < R.letters.length →
      LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) a (sigmaR s lay A R 1)
        (sigmaR s lay A R 1) := by
    rintro ⟨x, b⟩ hx
    obtain ⟨e, he, hxe⟩ : ∃ e ∈ R.letters, R.letter x = e := ⟨R.letters[x], List.getElem_mem hx, letter_eq hx⟩
    subst hxe
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hlet _ he
    intro y x' k l i j hi hj
    cases b with
    | false =>
      exact cube_of_ids (d := (R.letter x).1) hP hu hv (L := (R.letter x).2.1) (R := (R.letter x).2.2.2.1)
        (slotSize_aug h1) (slotSize_aug h3) (slotSize_aug hC1) (slotSize_aug hC1)
        (fun e' he' => h e' (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, he, List.mem_append_left _ he'⟩)))
        y x' k l i j hi hj
    | true =>
      exact cube_of_ids (d := (R.letter x).1) hP hu hv (L := (R.letter x).2.2.1) (R := (R.letter x).2.2.2.2.1)
        (slotSize_aug h2) (slotSize_aug h4) (slotSize_aug hC1) (slotSize_aug hC1)
        (fun e' he' => h e' (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, he, List.mem_append_right _ he'⟩)))
        y x' k l i j hi hj
  refine ⟨dual, fun a ha => ?_, fun D hD => pathChain_of_chainB _ _ _ (hch D hD), one⟩
  obtain ⟨x, b⟩ := a
  cases b
  · have := hR.cube x ha
    simpa [letterPathOf, rolePath] using this
  · exact dual x ha

/-- **The laws of the dual cubes and the based decoders at a passing certificate**: at matrices of the augmented
shape with its literals and further identities, the even checks with identities containing `moreOf` and `baseOf`
give the laws. -/
theorem baseLaws_of_extra {more : MoreIds} (hmo : ∀ c cc s lay, ∀ e ∈ moreOf c cc s lay, e ∈ more c cc s lay)
    (hba : ∀ c cc s lay, ∀ e ∈ baseOf c cc s lay, e ∈ more c cc s lay) {c : SheetCode} {cc : Option CycCode}
    {L : List ℝ} {s : Shape} {A : ℕ → FM} (hv : evenValid more c cc s = true) (hl : (evenAug s (layOf s)).Lits L A)
    (hex : (evenAug s (layOf s)).Extra A) : BaseLaws s (layOf s) (rolesOf s) A := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_cases hok : baseOK s (layOf s) (rolesOf s) = true
  · have hro : rolesOK s (layOf s) (rolesOf s) = true := by
      simp only [baseOK, Bool.and_eq_true] at hok; exact hok.1
    have hR : RoleLaws s (layOf s) A (rolesOf s) := roleLaws_of hl hro fun e he => hx e (hm e (hmo _ _ _ _ e (by
      simp only [moreOf, hro, ↓reduceIte]; exact he)))
    refine baseLaws_of hl hok hR fun e he => hx e (hm e (hba _ _ _ _ e ?_))
    simp only [baseOf, hok, ↓reduceIte]
    exact he
  · exfalso
    have hb : badId ∈ s.extra := hm badId (hba _ _ _ _ _ (by simp [baseOf, hok]))
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

/-! ### Computability -/

section Comp

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {f : α → ℕ}

/-- `rolePath` is primitive recursive in its arguments. -/
theorem pr_rolePath (hR : Primrec R) (hf : Primrec f) : Primrec fun a => rolePath (R a) (f a) := by
  have le := pr_letter hR hf
  exact Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp le))))))
    (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp le))))))

/-- `chainB` is primitive recursive in its arguments. -/
theorem pr_chainB (hR : Primrec R) {W : α → Word} (hW : Primrec W) :
    Primrec fun a => chainB (rolePath (R a)) 1 (W a) := by
  have lpo : Primrec₂ fun (a : α) (b : Letter) => letterPathOf (rolePath (R a)) b :=
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true))
      (Primrec.pair (snd.comp (pr_rolePath (hR.comp fst) (fst.comp snd)))
        (fst.comp (pr_rolePath (hR.comp fst) (fst.comp snd))))
      (pr_rolePath (hR.comp fst) (fst.comp snd))).to₂.of_eq fun a b => by
        unfold letterPathOf; split_ifs <;> rfl
  have step : Primrec₂ fun (a : α) (p : Option ℕ × Letter) => p.1.bind fun t =>
      if (letterPathOf (rolePath (R a)) p.2).1 = t then some (letterPathOf (rolePath (R a)) p.2).2 else none :=
    (option_bind (fst.comp snd) (Primrec.ite (Primrec.eq.comp (fst.comp (lpo.comp (fst.comp fst) (snd.comp (snd.comp fst))))
      snd) (option_some.comp (snd.comp (lpo.comp (fst.comp fst) (snd.comp (snd.comp fst))))) (const none)).to₂).to₂
  exact (Primrec.eq.decide.comp (list_foldl hW (const (some 1)) step) (const (some 1))).of_eq fun _ => rfl

/-- `dualCubeIds` is primitive recursive in its arguments. -/
theorem pr_dualCubeIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) :
    Primrec fun a => dualCubeIds (S a) (L a) (R a) := by
  have e : Primrec fun z : α × RoleLetter => z.2 := snd
  have inner := pr_cubeIds (hS.comp fst) (hL.comp fst) (fst.comp e) (fst.comp (snd.comp (snd.comp e)))
    (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))
    (pr_crossSlot (hR.comp fst) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))))
    (pr_crossSlot (hR.comp fst) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))))
  exact (list_flatMap (pr_letters hR) inner.to₂).of_eq fun _ => rfl

/-- `oneCubeIds` is primitive recursive in its arguments. -/
theorem pr_oneCubeIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) :
    Primrec fun a => oneCubeIds (S a) (L a) (R a) := by
  have e : Primrec fun z : α × RoleLetter => z.2 := snd
  have c1 := pr_crossSlot (hR.comp (fst : Primrec fun z : α × RoleLetter => z.1)) (const 1)
  have inner₁ := pr_cubeIds (hS.comp fst) (hL.comp fst) (fst.comp e) (fst.comp (snd.comp e))
    (fst.comp (snd.comp (snd.comp (snd.comp e)))) c1 c1
  have inner₂ := pr_cubeIds (hS.comp fst) (hL.comp fst) (fst.comp e) (fst.comp (snd.comp (snd.comp e)))
    (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp e))))) c1 c1
  exact (list_flatMap (pr_letters hR) (list_append.comp inner₁ inner₂).to₂).of_eq fun _ => rfl

end Comp

/-- **The further identities of the dual cubes and the based decoders are primitive recursive.** -/
theorem baseOf_primrec : Primrec fun x : Shape × EvenLayout => baseOf default none x.1 x.2 := by
  have hR := rolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  have ok : Primrec fun x : Shape × EvenLayout => baseOK x.1 x.2 (rolesOf x.1) :=
    (Primrec.and.comp (pr_rolesOK hR fst snd) (primrec_all (pr_decoders hR)
      (pr_chainB (hR.comp fst) (fst.comp (snd.comp (snd.comp snd)))).to₂)).of_eq fun _ => rfl
  exact (Primrec.ite (Primrec.eq.comp ok (const true))
    (list_append.comp (pr_dualCubeIds fst snd hR) (pr_oneCubeIds fst snd hR)) (const [badId])).of_eq fun _ => rfl

end SymPlGH.Decision.Even.Cert
