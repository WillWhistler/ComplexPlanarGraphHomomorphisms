module

public import SymPlGH.Decision.Even.Exist.ComplNF

/-!
# The laws of the completions of an even certificate

Section 42 (for each name one occurrence in such a reading within the path bound of Theorem 42.2 is chosen,
with `v_i : H_i → Z_i` its inverse decomposition column; for each transition `e : H_i ⊗ X → H_k` in the
encoding of one oriented letter, including every multiplicity, the map `Γ_e` is formed and bent to a state on
`Y = Z_i X Z_k^∨`, which is required to equal `∑_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})`, and both naturality equations and
allowedness of each `J_ν` are
checked). The generator `Γ_e = (v_n ⊗ 1_y) e† v_k†` of the shape is the flat read of a native map
(`BlockSys.gammaMat_eq`), so its bent state is a finite sum of terms of completed coupons, each natural for both
strands (`BlockSys.exists_genExpansionB`, CompletedBasis). A certificate whose name roles lay out a block system,
paths of every name, and for every generator such an expansion, satisfies the laws of the completions
(`BlockSys.complLaws_of_fill`).
-/

@[expose] public section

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

namespace BlockSys

variable {Q : RemData E} {K : KindObjs D.residuePalette} {nN n : ℕ} (bs : BlockSys Q K nN n)
variable {s : Shape} {A : ℕ → FM} {R : EvenRoles} {Pr : PRoles}

/-- Every letter of the word of a valid path is below `n`. -/
theorem pathOK_letters : ∀ (path : List (Letter × ℕ)) (c : ℕ), bs.PathOK c path → ∀ x ∈ pathWord path, x.1 < n
  | [], _, _ => by simp [pathWord]
  | (y, k) :: ps, c, ⟨hy, _, hok⟩ => by
    intro x hx
    simp only [pathWord, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hy
    · exact pathOK_letters ps _ hok x hx

/-- **The generator `Γ_e = (v_n ⊗ 1_y) e† v_k†` of the shape is the flat read of the native map** (Section 42). -/
theorem gammaMat_eq (hl : bs.Laid s A R Pr) (lay : EvenLayout) {Nr : NRoles} {g : (ℕ × Letter × ℕ) × NFCoupon}
    (hc : g.1.1 ≤ nN) (hy : g.1.2.1.1 < n) (hj : g.1.2.2 < bs.m g.1.1 g.1.2.1) {Wn Wk : List ELtr}
    (vn : Matrix (wordObj (Q.family K).obj Wn).X (wordObj (Q.family K).obj [.rem g.1.1]).X ℂ)
    (vk : Matrix (wordObj (Q.family K).obj Wk).X
      (wordObj (Q.family K).obj [.rem (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)]).X ℂ)
    (hn : vMat s R Pr ((evenAug s lay).mat A) (Nr.path g.1.1) =
      (g.1.1, eszL (Q.family K).sz Wn, (Q.family K).flat [.rem g.1.1] Wn vn))
    (hk : vMat s R Pr ((evenAug s lay).mat A) (Nr.path (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)) =
      (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩, eszL (Q.family K).sz Wk,
        (Q.family K).flat [.rem (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)] Wk vk)) :
    gammaMat s R Pr lay Nr A g = (Q.family K).flat Wk (Wn ++ [.rem (pieceRem nN g.1.2.1 + 1)])
      ((((Q.family K).splitMat Wn [.rem (pieceRem nN g.1.2.1 + 1)])ᴴ *
          (vn ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X
            (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X ℂ)) *
          (Q.family K).splitMat [.rem g.1.1] [.rem (pieceRem nN g.1.2.1 + 1)] *
          (bs.eApp g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)ᴴ) * vkᴴ) := by
  obtain ⟨sl, he, -⟩ := bs.stepEntry_eq hl hc hy hj
  have hge : genEntry s Pr g = (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩, [0], sl) := he
  have hdim := hl.dim
  have hd := bs.dimC_letter hl hy
  have hstep := congrArg (fun st : ℕ × ℕ × FM => st.2.2) (bs.vMStep_flat hl lay hc hy hj vn)
  simp only [vMStep, he] at hstep
  have hC : (Q.family K).flat Wk (Wn ++ [.rem (pieceRem nN g.1.2.1 + 1)])
      ((((Q.family K).splitMat Wn [.rem (pieceRem nN g.1.2.1 + 1)])ᴴ *
          (vn ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X
            (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X ℂ)) *
          (Q.family K).splitMat [.rem g.1.1] [.rem (pieceRem nN g.1.2.1 + 1)] *
          (bs.eApp g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)ᴴ) * vkᴴ) =
      fmul (eszL (Q.family K).sz (Wn ++ [.rem (pieceRem nN g.1.2.1 + 1)]))
        (eszL (Q.family K).sz [.rem (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)]) (eszL (Q.family K).sz Wk)
        ((Q.family K).flat [.rem (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)] (Wn ++ [.rem (pieceRem nN g.1.2.1 + 1)])
          (((Q.family K).splitMat Wn [.rem (pieceRem nN g.1.2.1 + 1)])ᴴ *
            (vn ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X
              (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X ℂ)) *
            (Q.family K).splitMat [.rem g.1.1] [.rem (pieceRem nN g.1.2.1 + 1)] *
            (bs.eApp g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)ᴴ))
        ((Q.family K).flat Wk [.rem (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)] vkᴴ) :=
    (Q.family K).flat_mul _ _
  have hM : (Q.family K).flat [.rem (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)] (Wn ++ [.rem (pieceRem nN g.1.2.1 + 1)])
      (((Q.family K).splitMat Wn [.rem (pieceRem nN g.1.2.1 + 1)])ᴴ *
        (vn ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X
          (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)]).X ℂ)) *
        (Q.family K).splitMat [.rem g.1.1] [.rem (pieceRem nN g.1.2.1 + 1)] *
        (bs.eApp g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)ᴴ) = _ := hstep.symm
  rw [hC, hM, (Q.family K).flat_conjTranspose]
  simp only [gammaMat, hge, hn, hk]
  simp only [eszL_append, Q.eszL_one K hdim, hd]

variable {wl : ℕ → Word} {lay : EvenLayout} {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}

/-- **The completions laid out in a shape** (Section 42): the block system in the decomposition lists, a path of every
name with the path of the unit empty, the generators of every name, letter and block, and for every generator a list
of terms holding completed coupons natural for both strands, bent onto the dual letters of the currents of their two
vacua, whose contraction with the vacuum columns is the column of the generator, which is the reading of `Γ_e`; the
vacua are vacua of currents of the banks, the maps of the terms are listed generators, and the letters of the currents
are distinct. The data of the term in the slot `k` are `nfd k`: the two currents, the completed coupon and its scale. -/
structure ComplFill (W : WholeFill E wl s lay R A) (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (Pr : PRoles)
    (B : BankRoles) (Nr : NRoles) (nfd : ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) : Prop where
  laid : bs.Laid s A R Pr
  nN_eq : lay.nN = nN
  path : ∀ k ≤ nN, bs.PathOK 0 (Nr.path k) ∧ bs.endCode (Nr.path k) = k
  pathZero : Nr.path 0 = []
  cover : ∀ k ≤ nN, ∀ x < R.letters.length, ∀ o, ∀ j < (s.eblk k (Pr.rem (x, o))).length,
    ∃ g ∈ Nr.2, g.1 = (k, (x, o), j)
  gen : ∀ g ∈ Nr.2, g.1.1 ≤ nN ∧ g.1.2.1.1 < R.letters.length ∧ g.1.2.2 < (s.eblk g.1.1 (Pr.rem g.1.2.1)).length ∧
    g.2.1 = genOut Nr g ++ bentW (genIn s Pr Nr g)
  terms : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2, t.2.1 = some (vacOf true (nfd t.1).2.1) ∧ t.2.2 = some (vacOf false (nfd t.1).1)
  natural : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2, ∀ sh, IsNaturalState E.dim q (E.pass sh)
    (expandW wl g.2.1 ++ [(E.bankN false (nfd t.1).1, false), (E.bankN true (nfd t.1).2.1, false)]) (nfd t.1).2.2.1
  jmat : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2, ∀ i < wdim R g.2.1, ∀ c < wdim R (termWord t),
    (evenAug s lay).mat A t.1 i c = (nfd t.1).2.2.2 * E.K.complexEmbedding ((nfd t.1).2.2.1
      (expandI E.dim wl g.2.1 (unflat (dimsOf R.dim g.2.1) i) ++
        (expandI E.dim wl (termWord t) (unflat (dimsOf R.dim (termWord t)) c)).reverse))
  col : ∀ g ∈ Nr.2, ∀ i < wdim R g.2.1, (evenAug s lay).mat A g.2.2.1 i 0 =
    (g.2.2.2.map fun t => expTerm E (nfd t.1).1 (nfd t.1).2.1 (nfd t.1).2.2.1 (nfd t.1).2.2.2
      (expandI E.dim wl g.2.1 (unflat (dimsOf R.dim g.2.1) i))).sum
  value : ∀ g ∈ Nr.2, ∀ b a, Valid R.dim (genOut Nr g) b → Valid R.dim (genIn s Pr Nr g) a →
    (g.2.2.2.map fun t => expTerm E (nfd t.1).1 (nfd t.1).2.1 (nfd t.1).2.2.1 (nfd t.1).2.2.2
      (expandI E.dim wl g.2.1 (b ++ a.reverse))).sum =
      gammaMat s R Pr lay Nr A g (flatOf (dimsOf R.dim (genOut Nr g)) b) (flatOf (dimsOf R.dim (genIn s Pr Nr g)) a)
  vac : ∀ sh M, ∃ m ∈ B.curs, m.1 = sh ∧ m.2.1 = (vacOf sh M).1 ∧ m.2.2.1 = (vacOf sh M).2
  cat : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2, (remCodes Pr (termWord t), remCodes Pr g.2.1, t.1) ∈ s.catGens
  curLetters : (B.curs.map fun m => m.2.1).Nodup

/-- **The laws of the completions of an even certificate** (Section 42). -/
theorem complLaws_of_fill (Mi : MirrorData D.residuePalette) (W : WholeFill E wl s lay R A)
    (V : VacFill E vacOf wl s lay R A) {B : BankRoles} {Nr : NRoles}
    {nfd : ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ} (F : bs.ComplFill W vacOf Pr B Nr nfd) :
    ComplLaws s R Pr lay B Nr A where
  path := fun k hk => by
    obtain ⟨hok, hend⟩ := F.path k (F.nN_eq ▸ hk)
    obtain ⟨h1, h2⟩ := bs.pathOK_of F.laid hok
    exact ⟨h1, h2.trans hend⟩
  iso := fun k hk i hi j hj => by
    obtain ⟨hok, hend⟩ := F.path k (F.nN_eq ▸ hk)
    obtain ⟨v, -, hvv, hv⟩ := bs.exists_nameColumn Mi F.laid lay hok
    have hd : dimC s k = dimC s (bs.endCode (Nr.path k)) := by rw [hend]
    rw [hv, hd]
    exact iso_of_column F.laid.dim hvv (hd ▸ hi) j
  cover := fun k hk => F.cover k (F.nN_eq ▸ hk)
  gen := fun g hg => by
    obtain ⟨h1, h2, h3, h4⟩ := F.gen g hg
    refine ⟨F.nN_eq ▸ h1, h2, h3, ?_, h4⟩
    rw [F.nN_eq]
    have hy : g.1.2.1.1 < n := F.laid.len ▸ h2
    have hj : g.1.2.2 < bs.m g.1.1 g.1.2.1 := by
      obtain ⟨slot, heb, -⟩ := F.laid.eblk _ h1 _ hy
      rwa [F.laid.rem _ hy, heb, List.length_ofFn] at h3
    obtain ⟨sl, he, -⟩ := bs.stepEntry_eq F.laid h1 hy hj
    show (stepEntry s Pr g.1.1 (g.1.2.1, g.1.2.2)).1 ≤ nN
    rw [he]
    exact bs.code_le _ _ _
  value := fun g hg b a vb va => by
    obtain ⟨-, -, -, hw⟩ := F.gen g hg
    have hv : Valid R.dim g.2.1 (b ++ a.reverse) := by rw [hw]; exact valid_append vb (valid_bentW va)
    rw [← F.value g hg b a vb va, F.col g hg _ (flat_lt_of_valid hv), unflat_flatOf (valid_forall₂ hv)]
  nat := fun g hg t ht sh => by
    obtain ⟨hB, hA⟩ := F.terms g hg t ht
    obtain ⟨h1, h2, h3, hw⟩ := F.gen g hg
    have hy : g.1.2.1.1 < n := F.laid.len ▸ h2
    have hj : g.1.2.2 < bs.m g.1.1 g.1.2.1 := by
      obtain ⟨slot, heb, -⟩ := F.laid.eblk _ h1 _ hy
      rwa [F.laid.rem _ hy, heb, List.length_ofFn] at h3
    obtain ⟨sl, he, -⟩ := bs.stepEntry_eq F.laid h1 hy hj
    have hge : (genEntry s Pr g).1 = bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩ := by
      show (stepEntry s Pr g.1.1 (g.1.2.1, g.1.2.2)).1 = _
      rw [he]
    have hP : ∀ x ∈ g.2.1, x.1 < R.letters.length := by
      intro x hx
      rw [F.laid.len]
      rw [hw] at hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [genOut, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact bs.pathOK_letters _ 0 (F.path _ h1).1 x hx
        · exact hy
      · simp only [bentW, List.mem_map, List.mem_reverse] at hx
        obtain ⟨x', hx', rfl⟩ := hx
        simp only [genIn, hge] at hx'
        exact bs.pathOK_letters _ 0 (F.path _ (bs.code_le _ _ _)).1 x' hx'
    exact expNat_term W V hP hB hA (F.natural g hg t ht) (F.jmat g hg t ht) sh
  dec := fun g hg i hi => by
    rw [F.col g hg i hi]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨hB, hA⟩ := F.terms g hg t ht
    exact (expDec_term W V hB hA (F.jmat g hg t ht) hi).symm
  vac := fun g hg t ht => by
    obtain ⟨hB, hA⟩ := F.terms g hg t ht
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rw [hB, Option.some.injEq] at hb
      subst hb
      exact F.vac true _
    · rw [hA, Option.some.injEq] at hb
      subst hb
      exact F.vac false _
  cat := F.cat
  pathZero := F.pathZero
  curLetters := F.curLetters

end BlockSys

end SymPlGH.Decision.Even.Exist
