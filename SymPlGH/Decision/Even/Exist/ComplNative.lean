module

public import SymPlGH.Decision.Even.Exist.ComplFill
public import SymPlGH.Decision.Even.Exist.GenNative

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maps of the expansions of the completions are members of the native class

Section 42 (the allowedness of each `J_ν`) and Theorem 42.2 (every transition is native). A native state on a
word followed by the dual of a second word, unbent by the coordinate caps of the second word, is a native map from the
second word to the first (`NativeE.unbendRight`). The map of a term of the expansion of a generator of the completions
is a completed coupon, an actual state, bent onto the dual letters of the currents of its two vacua; so it is native,
and its slot is a member of the native class of the remainders (`RemData.mem_nc_exp`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

/-- **A native state unbent on the right is a native map** (Section 42): the state on `W ++ V^∨` followed by the
coordinate cap of `V` is the map `V → W` whose entry at `(w, v)` is the entry of the state at `w ++ v.reverse`. -/
theorem NativeE.unbendRight (Mi : MirrorData D.residuePalette) {V W : Word} {g : List ℕ → List ℕ → ℂ}
    (hg : NativeE E [] (W ++ WordNode.dualWord V) g) :
    NativeE E V W (fun w v => g (w ++ v.reverse) []) := by
  have hcap := NativeE.adj Mi (NativeE.cup (E := E) V)
  have h1 := NativeE.tensor Mi hg (NativeE.id (E := E) V)
  have h2 := NativeE.tensor Mi (NativeE.id (E := E) W) hcap
  rw [List.nil_append, List.append_assoc] at h1
  rw [List.append_nil] at h2
  have hc := NativeE.comp h1 h2
  refine hc.congr fun o i vo vi => ?_
  have hl := length_dualWord' V
  have lo : o.length = W.length := (List.Forall₂.length_eq vo).symm
  have vi' : Valid E.dim (WordNode.dualWord V) i.reverse := by
    rw [valid_dualWord_iff, List.reverse_reverse]; exact vi
  rw [sumOver_append_words]
  have inner : ∀ m₁, Valid E.dim W m₁ →
      sumOver E.dim (WordNode.dualWord V ++ V) (fun m' =>
        ((if o.take W.length = (m₁ ++ m').take W.length then (1 : ℂ) else 0) *
          star (if ((m₁ ++ m').drop W.length).drop V.length = (((m₁ ++ m').drop W.length).take V.length).reverse
            then (1 : ℂ) else 0)) *
        (g ((m₁ ++ m').take (W ++ WordNode.dualWord V).length) (i.take ([] : Word).length) *
          (if (m₁ ++ m').drop (W ++ WordNode.dualWord V).length = i.drop ([] : Word).length then (1 : ℂ) else 0))) =
        (if o = m₁ then (1 : ℂ) else 0) * g (m₁ ++ i.reverse) [] := by
    intro m₁ v₁
    have l₁ : m₁.length = W.length := (List.Forall₂.length_eq v₁).symm
    rw [sumOver_append_words]
    have mid : ∀ m₂, Valid E.dim (WordNode.dualWord V) m₂ →
        sumOver E.dim V (fun m₃ =>
          ((if o.take W.length = (m₁ ++ (m₂ ++ m₃)).take W.length then (1 : ℂ) else 0) *
            star (if ((m₁ ++ (m₂ ++ m₃)).drop W.length).drop V.length =
              (((m₁ ++ (m₂ ++ m₃)).drop W.length).take V.length).reverse then (1 : ℂ) else 0)) *
          (g ((m₁ ++ (m₂ ++ m₃)).take (W ++ WordNode.dualWord V).length) (i.take ([] : Word).length) *
            (if (m₁ ++ (m₂ ++ m₃)).drop (W ++ WordNode.dualWord V).length = i.drop ([] : Word).length
              then (1 : ℂ) else 0))) =
          (if m₂ = i.reverse then (1 : ℂ) else 0) * ((if o = m₁ then (1 : ℂ) else 0) * g (m₁ ++ m₂) []) := by
      intro m₂ v₂
      have l₂ : m₂.length = V.length := by rw [← hl]; exact (List.Forall₂.length_eq v₂).symm
      have l₁₂ : (m₁ ++ m₂).length = (W ++ WordNode.dualWord V).length := by
        simp only [List.length_append, l₁, l₂, hl]
      refine (sumOver_congr _ _ fun m₃ _ => ?_).trans (MagicBlocks.sumOver_delta E.dim V i vi (fun _ =>
        (if m₂ = i.reverse then (1 : ℂ) else 0) * ((if o = m₁ then (1 : ℂ) else 0) * g (m₁ ++ m₂) [])))
      simp only [List.take_of_length_le (le_of_eq lo), List.take_left' l₁, List.drop_left' l₁, List.take_left' l₂,
        List.drop_left' l₂, List.length_nil, List.take_zero, List.drop_zero]
      rw [← List.append_assoc, List.take_left' l₁₂, List.drop_left' l₁₂]
      by_cases h₃ : i = m₃
      · subst h₃
        by_cases h₂ : m₂ = i.reverse
        · subst h₂
          simp
        · have h₂' : ¬ i = m₂.reverse := fun h => h₂ (by rw [h, List.reverse_reverse])
          simp [h₂, h₂']
      · simp [h₃, Ne.symm h₃]
    refine (sumOver_congr _ _ mid).trans ?_
    refine (sumOver_congr _ _ fun m₂ _ => ?_).trans (MagicBlocks.sumOver_delta E.dim (WordNode.dualWord V) i.reverse vi'
      (fun m₂ => (if o = m₁ then (1 : ℂ) else 0) * g (m₁ ++ m₂) []))
    by_cases h : m₂ = i.reverse
    · subst h
      simp
    · simp [h, Ne.symm h]
  refine (sumOver_congr _ _ inner).trans ?_
  exact MagicBlocks.sumOver_delta E.dim W o vo (fun m₁ => g (m₁ ++ i.reverse) [])

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette) (Mi : MirrorData D.residuePalette) {nN : ℕ}
variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {wl : ℕ → Word}
  {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}

/-- **The map of a term of the expansion of a generator of the completions is a member of the native class**
(Section 42 and Theorem 42.2): it is a completed coupon, an actual state, bent onto the dual letters of the currents
of its vacua. -/
theorem mem_nc_exp (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (V : VacFill E vacOf wl s lay R A) {P : Word} {t : NFTerm} {a : DL.Label} {b : DR.Label} {J : List ℕ → E.K.K}
    {κ : ℂ} (hP : ∀ x ∈ P, x.1 < R.letters.length) (hB : t.2.1 = some (vacOf true b))
    (hA : t.2.2 = some (vacOf false a))
    (hact : E.ActualState (expandW wl P ++ [(E.bankN false a, false), (E.bankN true b, false)]) J)
    (hJ : ∀ i < wdim R P, ∀ c < wdim R (termWord t), (evenAug s lay).mat A t.1 i c = κ * E.K.complexEmbedding
      (J (expandI E.dim wl P (unflat (dimsOf R.dim P) i) ++
        (expandI E.dim wl (termWord t) (unflat (dimsOf R.dim (termWord t)) c)).reverse)))
    (hk : t.1 < s.mats.length) (hrows : s.rows t.1 = wdim R P) (hcols : s.cols t.1 = wdim R (termWord t)) :
    s.mat A t.1 ∈ ((Q.family K).nc Mi).N (remLtrs ((termWord t).map (pieceRem nN))) (remLtrs (P.map (pieceRem nN))) := by
  have hX := termWord_letters V hB hA
  have hexpW := expandW_termWord V hB hA
  have hs := NativeE.state hact
  have hs' : NativeE E [] (expandW wl P ++ WordNode.dualWord (expandW wl (termWord t)))
      (fun o _ => E.K.complexEmbedding (J o)) := by
    rw [hexpW, dualWord_dualWord]
    exact hs
  have hu := NativeE.smul κ (NativeE.unbendRight Mi hs')
  refine Q.mem_nc_slot K Mi hQ W hX hP hu hk hrows hcols fun y x vy vx => ?_
  rw [hJ _ (flat_lt_of_valid vy) _ (flat_lt_of_valid vx), unflat_flatOf (valid_forall₂ vy),
    unflat_flatOf (valid_forall₂ vx)]

end RemData

end SymPlGH.Decision.Even.Exist
