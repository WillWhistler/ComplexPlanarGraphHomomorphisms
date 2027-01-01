module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardPorts

/-!
# The coordinates of the nonzero entries of the blocks of the guarded roles, by the shapes of their words

See Lemma 17.27. The words of the guarded roles other than the counit have five shapes: one letter
to two (copy, split, cup), two letters to none (cap), one letter to one (edge), a line and a letter to one letter (the
fields) and a line and a letter to none (the leaf). For each shape, a tuple in the supports of the projectors of the
ports of a role steps its labels as the law of the role prescribes when the projectors step the labels of the
coordinates in their supports by the tags and the lines by their steps (`hin_one`, …, `hout_zero`), and a nonzero entry
of the block of the role at a configuration and a label has its coordinates in the supports of the projectors of the
ports at the labels the law prescribes from the label (`coords_one_two`, …, `coords_line_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-- The label of a path at the length of its word is its last label. -/
theorem lab_eq_last {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {w : List (Fin n)} (p : Path Λ w) (m : ℕ)
    (hm : w.length = m) : lab p m = p (Fin.last _) := by
  subst hm
  exact lab_last p

section Shapes

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {trXL : Bool → J₀ → J₀ → G}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
  {σ' : Fin T.letters → ι} {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-! ## The steps of the tuples in the supports of the projectors of the ports -/

omit [NeZero sd] in
/-- **The steps of an input of one letter in the support of the projector of its port.** -/
theorem hin_one (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x : Fin T.letters)
    (hx : IsSortT ρ x) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (τ : Config d) (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 = [some (tagSteps tagTr τ.1)])
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ p i)
    (hne : InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) := by
  rw [hcs]
  refine stepsOK_of_posOp_eq Φ (someL σ') hw _ _ p i rfl ?_ hfit hne
  intro m hm h hc s hs
  obtain rfl : m = 0 := by simpa using hm
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
  subst hc
  rw [hP] at hs
  exact TC.step _ _ s hx hs

omit [NeZero sd] in
/-- **The steps of an input of two letters in the supports of the projectors of its ports.** -/
theorem hin_two (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hx₂ : IsSortT ρ x₂)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂]) (τ : Config d)
    (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 = [some (tagSteps tagTr τ.1), some (tagSteps tagTr τ.2.1)])
    (hP₀ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hP₁ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.1)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ p i)
    (hne : InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) := by
  rw [hcs]
  refine stepsOK_of_posOp_eq Φ (someL σ') hw _ _ p i rfl ?_ hfit hne
  intro m hm h hc s hs
  have hm2 : m < 2 := by simpa using hm
  interval_cases m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    rw [hP₀] at hs
    exact TC.step _ _ s hx₁ hs
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    rw [hP₁] at hs
    exact TC.step _ _ s hx₂ hs

omit [NeZero sd] in
/-- **The steps of an input of a line and a letter in the support of the projector of the port of the letter.**
-/
theorem hin_line (hL : LineDims ρ lineR Φ (someL σ')) (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W)
    (ℓ : LineLetter N) (x : Fin T.letters) (hx : IsSortT ρ x)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x]) (τ : Config d)
    (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 = [some (lineR ℓ), some (tagSteps tagTr τ.1)])
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ p i)
    (hne : InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) := by
  rw [hcs]
  refine stepsOK_of_posOp_eq Φ (someL σ') hw _ _ p i rfl ?_ hfit hne
  intro m hm h hc s hs
  have hm2 : m < 2 := by simpa using hm
  interval_cases m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact line_step ρ lineR hL ℓ s
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    rw [hP] at hs
    exact TC.step _ _ s hx hs

omit [NeZero sd] in
/-- **The steps of an output of one letter in the support of the projector of its port.** -/
theorem hout_one (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x : Fin T.letters)
    (hx : IsSortT ρ x) (hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (τ : Config d) (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 = [some (tagSteps tagTr τ.2.1)])
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1)
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ q o)
    (hne : InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q) := by
  rw [hcs]
  refine stepsOK_of_posOp_eq Φ (someL σ') hw _ _ q o rfl ?_ hfit hne
  intro m hm h hc s hs
  obtain rfl : m = 0 := by simpa using hm
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
  subst hc
  rw [hQ] at hs
  exact TC.step _ _ s hx hs

omit [NeZero sd] in
/-- **The steps of an output of two letters in the supports of the projectors of its ports.** -/
theorem hout_two (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hx₂ : IsSortT ρ x₂)
    (hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂]) (τ : Config d)
    (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 =
      [some (tagSteps tagTr τ.2.1), some (tagSteps tagTr τ.2.2)])
    (hQ₀ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.2)
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ q o)
    (hne : InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q) := by
  rw [hcs]
  refine stepsOK_of_posOp_eq Φ (someL σ') hw _ _ q o rfl ?_ hfit hne
  intro m hm h hc s hs
  have hm2 : m < 2 := by simpa using hm
  interval_cases m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    rw [hQ₀] at hs
    exact TC.step _ _ s hx₁ hs
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    rw [hQ₁] at hs
    exact TC.step _ _ s hx₂ hs

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] [NeZero sd] in
/-- **The steps of an empty output.** -/
theorem hout_zero (k : CompiledRole N W) (τ : Config d) (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 = [])
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q) := by
  rw [hcs]
  trivial

/-! ## The coordinates of the nonzero entries -/

/-- **The coordinates of a nonzero entry of a role from one letter to two**: the input in the support of the projector
of the first tag between the label and the end of the input, the outputs in those of the second and third tags through
the step of the second. -/
theorem coords_one_two (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂]) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hQ₀ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.2) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    ∃ (s : Fin (pdim Φ (someL σ') x)) (s₁ : Fin (pdim Φ (someL σ') x₁)) (s₂ : Fin (pdim Φ (someL σ') x₂)),
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s, tupT Φ (someL σ') (sOf ρ) tup x s j)) ∧
      tupStrands crd Fr tup o =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x₁ s₁, tupT Φ (someL σ') (sOf ρ) tup x₁ s₁ j)) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x₂ s₂, tupT Φ (someL σ') (sOf ρ) tup x₂ s₂ j)) ∧
      InSupp (Pt x τ.1) s ∧ InSupp (Pt x₁ τ.2.1) s₁ ∧ InSupp (Pt x₂ τ.2.2) s₂ ∧
      coordLabels Φ (someL σ') x s = (l, endOf ρ tagTr lineR k τ l) ∧
      coordLabels Φ (someL σ') x₁ s₁ = (l, (tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l) ∧
      coordLabels Φ (someL σ') x₂ s₂ = ((tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l, endOf ρ tagTr lineR k τ l) := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  obtain ⟨s, hs, hsl, hsP⟩ := word_one_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup x hw _ i p hpf hi
  obtain ⟨s₁, s₂, hs₁₂, hl₁, hl₂, hP₁, hP₂⟩ := word_two_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup x₁ x₂ hw' _ o q hqf ho
  rw [hP] at hsP
  rw [hQ₀] at hP₁
  rw [hQ₁] at hP₂
  have st₁ := TC.step _ _ s₁ hx₁ hP₁
  rw [hl₁, lab_zero, hq0] at st₁
  dsimp only at st₁
  refine ⟨s, s₁, s₂, hs, hs₁₂, hsP, hP₁, hP₂, ?_, ?_, ?_⟩
  · rw [hsl, lab_zero, hp0, lab_eq_last p 1 (by rw [hw]; rfl), hpl]
  · rw [hl₁, lab_zero, hq0, st₁]
  · rw [hl₂, st₁, lab_eq_last q 2 (by rw [hw']; rfl), hql]

/-- **The coordinates of a nonzero entry of a role from one letter to one**: the input in the support of the projector
of the first tag, the output in that of the second, both between the label and the end of the input. -/
theorem coords_one_one (k : CompiledRole N W) (x x' : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x']) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    ∃ (s : Fin (pdim Φ (someL σ') x)) (s' : Fin (pdim Φ (someL σ') x')),
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s, tupT Φ (someL σ') (sOf ρ) tup x s j)) ∧
      tupStrands crd Fr tup o =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x' s', tupT Φ (someL σ') (sOf ρ) tup x' s' j)) ∧
      InSupp (Pt x τ.1) s ∧ InSupp (Pt x' τ.2.1) s' ∧
      coordLabels Φ (someL σ') x s = (l, endOf ρ tagTr lineR k τ l) ∧
      coordLabels Φ (someL σ') x' s' = (l, endOf ρ tagTr lineR k τ l) := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  obtain ⟨s, hs, hsl, hsP⟩ := word_one_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup x hw _ i p hpf hi
  obtain ⟨s', hs', hsl', hsQ⟩ := word_one_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup x' hw' _ o q hqf ho
  rw [hP] at hsP
  rw [hQ] at hsQ
  refine ⟨s, s', hs, hs', hsP, hsQ, ?_, ?_⟩
  · rw [hsl, lab_zero, hp0, lab_eq_last p 1 (by rw [hw]; rfl), hpl]
  · rw [hsl', lab_zero, hq0, lab_eq_last q 1 (by rw [hw']; rfl), hql]

/-- **The coordinates of a nonzero entry of a role from two letters to none**: the inputs in the supports of the
projectors of the first and second tags through the step of the first, from the label back to it. -/
theorem coords_two_zero (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = []) (τ : Config d)
    (hP₀ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hP₁ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    ∃ (s₁ : Fin (pdim Φ (someL σ') x₁)) (s₂ : Fin (pdim Φ (someL σ') x₂)),
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x₁ s₁, tupT Φ (someL σ') (sOf ρ) tup x₁ s₁ j)) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x₂ s₂, tupT Φ (someL σ') (sOf ρ) tup x₂ s₂ j)) ∧
      tupStrands crd Fr tup o = [] ∧
      InSupp (Pt x₁ τ.1) s₁ ∧ InSupp (Pt x₂ τ.2.1) s₂ ∧
      coordLabels Φ (someL σ') x₁ s₁ = (l, (tagSteps tagTr τ.1 : Equiv.Perm J₀) • l) ∧
      coordLabels Φ (someL σ') x₂ s₂ = ((tagSteps tagTr τ.1 : Equiv.Perm J₀) • l, l) := by
  obtain ⟨⟨q, hq0, hql, -⟩, ⟨p, hp0, hpl, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  obtain ⟨s₁, s₂, hs₁₂, hl₁, hl₂, hP₁', hP₂'⟩ := word_two_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup x₁ x₂ hw _ i p hpf hi
  rw [hP₀] at hP₁'
  rw [hP₁] at hP₂'
  have hlen : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length = 0 := by
    rw [hw']
    rfl
  have hc : endOf ρ tagTr lineR k τ l = l := by
    rw [← hql, ← hq0]
    exact congrArg q (Fin.ext (by rw [Fin.val_last, Fin.val_zero]; exact hlen))
  have st₁ := TC.step _ _ s₁ hx₁ hP₁'
  rw [hl₁, lab_zero, hp0] at st₁
  dsimp only at st₁
  refine ⟨s₁, s₂, hs₁₂, toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup hw' o, hP₁', hP₂', ?_, ?_⟩
  · rw [hl₁, lab_zero, hp0, st₁]
  · rw [hl₂, st₁, lab_eq_last p 2 (by rw [hw]; rfl), hpl, hc]

/-- **The coordinates of a nonzero entry of a role from a line and a letter to one letter**: the line from the label
through its step, the input letter in the support of the projector of the first tag from there, the output in that of
the second, the inputs and the output between the label and the end of the input. -/
theorem coords_line_one (hL : LineDims ρ lineR Φ (someL σ'))
    (k : CompiledRole N W) (ℓ : LineLetter N) (x x' : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x']) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1)
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    ∃ (s₀ : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))) (s : Fin (pdim Φ (someL σ') x))
      (s' : Fin (pdim Φ (someL σ') x')),
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s₀, tupT Φ (someL σ') (sOf ρ) tup _ s₀ j)) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s, tupT Φ (someL σ') (sOf ρ) tup x s j)) ∧
      tupStrands crd Fr tup o =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x' s', tupT Φ (someL σ') (sOf ρ) tup x' s' j)) ∧
      InSupp (Pt x τ.1) s ∧ InSupp (Pt x' τ.2.1) s' ∧
      coordLabels Φ (someL σ') _ s₀ = (l, lineR ℓ • l) ∧
      coordLabels Φ (someL σ') x s = (lineR ℓ • l, endOf ρ tagTr lineR k τ l) ∧
      coordLabels Φ (someL σ') x' s' = (l, endOf ρ tagTr lineR k τ l) := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  obtain ⟨s₀, s, hs, hl₀, hl₁, -, hsP⟩ := word_two_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup _ x hw _ i p hpf hi
  obtain ⟨s', hs', hsl', hsQ⟩ := word_one_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup x' hw' _ o q hqf ho
  rw [hP] at hsP
  rw [hQ] at hsQ
  have st₀ := line_step ρ lineR hL ℓ s₀
  rw [hl₀, lab_zero, hp0] at st₀
  dsimp only at st₀
  refine ⟨s₀, s, s', hs, hs', hsP, hsQ, ?_, ?_, ?_⟩
  · rw [hl₀, lab_zero, hp0, st₀]
  · rw [hl₁, st₀, lab_eq_last p 2 (by rw [hw]; rfl), hpl]
  · rw [hsl', lab_zero, hq0, lab_eq_last q 1 (by rw [hw']; rfl), hql]

/-- **The coordinates of a nonzero entry of a role from a line and a letter to none**: the line from the label through
its step, the letter in the support of the projector of the first tag from there back to the label. -/
theorem coords_line_zero (hL : LineDims ρ lineR Φ (someL σ'))
    (k : CompiledRole N W) (ℓ : LineLetter N) (x : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = []) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    ∃ (s₀ : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))) (s : Fin (pdim Φ (someL σ') x)),
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s₀, tupT Φ (someL σ') (sOf ρ) tup _ s₀ j)) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s, tupT Φ (someL σ') (sOf ρ) tup x s j)) ∧
      tupStrands crd Fr tup o = [] ∧ InSupp (Pt x τ.1) s ∧
      coordLabels Φ (someL σ') _ s₀ = (l, lineR ℓ • l) ∧ coordLabels Φ (someL σ') x s = (lineR ℓ • l, l) := by
  obtain ⟨⟨q, hq0, hql, -⟩, ⟨p, hp0, hpl, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  obtain ⟨s₀, s, hs, hl₀, hl₁, -, hsP⟩ := word_two_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup _ x hw _ i p hpf hi
  rw [hP] at hsP
  have hlen : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length = 0 := by
    rw [hw']
    rfl
  have hc : endOf ρ tagTr lineR k τ l = l := by
    rw [← hql, ← hq0]
    exact congrArg q (Fin.ext (by rw [Fin.val_last, Fin.val_zero]; exact hlen))
  have st₀ := line_step ρ lineR hL ℓ s₀
  rw [hl₀, lab_zero, hp0] at st₀
  dsimp only at st₀
  refine ⟨s₀, s, hs, toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup hw' o, hsP, ?_, ?_⟩
  · rw [hl₀, lab_zero, hp0, st₀]
  · rw [hl₁, st₀, lab_eq_last p 2 (by rw [hw]; rfl), hpl, hc]

end Shapes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
