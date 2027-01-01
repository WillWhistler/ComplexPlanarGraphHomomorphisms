module

public import SymPlGH.Decision.Even.Exist.SiteStrips
public import SymPlGH.Decision.Even.Exist.ReplicaHeadTail
public import SymPlGH.Decision.Even.Exist.Interval
public import SymPlGH.Decision.Even.Exist.CertNames
public import SymPlGH.Decision.Even.CertPieces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The interval laws of an even certificate from its fills

Section 42 (a tree is a finite plane tree of COPY vertices, strips and decoders) and Theorem 42.2 (every
unmarked tree and its adjoint are native by planarity and actualness of the pieces, so its name test holds, and
consequently `T̄_LL` lies in the native span at the neutral left pair and passes the linear test of Theorem 41.3).

With the kinds the physical sites of the two shores (`siteKinds`), every piece of the layout is a member of the native
class of the certificate (`RemData.piece_mem`): the binary and nullary COPY and the counit by the coordinate COPY and
the uniform vector of the sites, the strips by `RemData.mem_nc_strip`, and the decoder pieces, the adjoints of the
decoders, by the nativeness of the decoders. With the word laws, the names of the remainders and the replica test on
the native maps of the mark leg (`ReplicaHeadTail`), the interval laws hold (`RemData.intervalLaws_of`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

section Facts

variable {s : Shape} {lay : EvenLayout} {R : EvenRoles} {Pq : PRoles}

/-- A tag passing the index check has kind at most four. -/
theorem tagIdx_le {t : PTag} (h : tagIdx R t = true) : t.1 ≤ 4 := by
  obtain ⟨n, sh, x, b⟩ := t
  unfold tagIdx at h
  rcases n with _ | _ | _ | _ | _ | n <;> simp_all

/-- **The integer facts of the pieces and decoders** carried by the check of the piece roles: every piece has a tag
of form at most `4` and an old tensor slot of the size of its tag, and every decoder has an old slot and a word of
letters of the certificate. -/
theorem pcOK_facts (hok : pcOK s lay R Pq = true) :
    (∀ i < lay.pieces.length, (Pq.tag i).1 ≤ 4 ∧ pslot (lay.pieces.getD i default) < s.mats.length ∧
      s.rows (pslot (lay.pieces.getD i default)) = (tagSize lay R (Pq.tag i)).1 ∧
      s.cols (pslot (lay.pieces.getD i default)) = (tagSize lay R (Pq.tag i)).2) ∧
    (∀ D ∈ R.decoders, D.2.2.2 < s.mats.length ∧ ∀ a ∈ D.2.2.1, a.1 < R.letters.length) := by
  simp only [pcOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.any_eq_true,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, -⟩, -⟩, -⟩, -⟩, -⟩, hpc⟩, -⟩, -⟩, -⟩ := hok
  refine ⟨fun i hi => ?_, fun D hD => ?_⟩
  · have h := (hpc i hi).2
    simp only [slotSizeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨tagIdx_le (hpc i hi).1.1.2, h.1.1, h.1.2, h.2⟩
  · simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    have h := hR.2 D hD
    have h1 := h.1
    simp only [slotSizeB, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h.2⟩

/-- With one piece kind and mark kind zero, the kind of each shore is its shore kind. -/
theorem kind_shoreKind {lay : EvenLayout} {Pq : PRoles} (hQ1 : Pq.1 = 1) (hmk : lay.mk = 0) (sh : Bool) :
    Pq.kind lay sh = shoreKind sh := by
  cases sh <;> simp [PRoles.kind, shoreKind, hQ1, hmk]

/-- The parent word of `k + 1` is the kind `k`. -/
theorem parW_succ (k : ℕ) : parW (k + 1) = [.kind k] := by simp [parW]

end Facts

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}
  {Pq : PRoles} {wl : ℕ → Word} {nN : ℕ}

namespace RemData

variable (Q : RemData E) (Mi : MirrorData D.residuePalette)

/-- **The pieces of an even certificate are members of its native class** (Theorem 42.2: every unmarked tree and its
adjoint are native by planarity and actualness of the pieces): the binary and nullary COPY and the counit of the
sites, the strips, and the decoder pieces, the adjoints of the native decoders. -/
theorem piece_mem (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (hw : ∀ c, (Q.family (siteKinds DL DR)).sz (.rem c) = dimC s c)
    (hmk : lay.mk = 0) (hpcOK : pcOK s lay R Pq = true) (hpc : PcLaws s lay R Pq A) (hQ1 : Pq.1 = 1)
    (hrem : ∀ x < R.letters.length, ∀ b, Pq.rem (x, b) = pieceRem nN (x, b))
    (hdec : ∀ Dd ∈ R.decoders, s.mat A Dd.2.2.2 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N
      (Dd.2.2.1.map fun a => ELtr.rem (Pq.rem a + 1)) [.kind (shoreKind Dd.2.1)]) :
    ∀ p ∈ lay.pieces, s.mat A (pslot p) ∈ ((Q.family (siteKinds DL DR)).nc Mi).N (parW p.1) (p.2.1.map slotL) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ : ∃ i, ∃ _ : i < lay.pieces.length, lay.pieces.getD i default = p := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hp
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, h]⟩
  obtain ⟨hfle, hold, hrows, hcols⟩ := (pcOK_facts hpcOK).1 i hi
  have hshape := hpc.shape i hi
  have hP : lay.P = q := W.P
  have hmat : ∀ z w, (evenAug s lay).mat A (pslot (lay.pieces.getD i default)) z w =
      s.mat A (pslot (lay.pieces.getD i default)) z w := fun z w => by rw [evenAug_mat_old s lay A hold]
  have hbox : Boxed (tagSize lay R (Pq.tag i)).1 (tagSize lay R (Pq.tag i)).2
      (s.mat A (pslot (lay.pieces.getD i default))) := by
    rw [← hrows, ← hcols]; exact boxed_fbox _ _ _
  have hks : ∀ sh, (Q.family (siteKinds DL DR)).kindSz (shoreKind sh) = q := fun sh => siteSz_shoreKind sh
  rcases hf : (Pq.tag i).1 with _ | _ | _ | _ | _ | n
  · -- binary COPY
    simp only [pieceShape, hf, Prod.mk.injEq] at hshape
    obtain ⟨hp1, hp2⟩ := hshape
    rw [hp1, hp2, kind_shoreKind hQ1 hmk, parW_succ]
    simp only [List.map_cons, List.map_nil, slotL_kind]
    simp only [tagSize, hf] at hbox
    refine (Q.family (siteKinds DL DR)).mem_nc_copy2 Mi _ (siteKinds_copy _) ?_ ?_
    · rw [hks]; rw [hP] at hbox; exact hbox
    · intro c₁ hc₁ c₂ hc₂ p' hp'
      rw [hks] at hc₁ hc₂ hp' ⊢
      have h := hpc.copy2 i hi hf c₁ (by rw [hP]; exact hc₁) c₂ (by rw [hP]; exact hc₂) p' (by rw [hP]; exact hp')
      simp only [pcT] at h
      rw [hmat, hP] at h
      exact h
  · -- nullary COPY
    simp only [pieceShape, hf, Prod.mk.injEq] at hshape
    obtain ⟨hp1, hp2⟩ := hshape
    rw [hp1, hp2, kind_shoreKind hQ1 hmk, parW_succ, List.map_nil]
    simp only [tagSize, hf] at hbox
    refine (Q.family (siteKinds DL DR)).mem_nc_copy0 Mi _ (siteKinds_ones Mi _) ?_ ?_
    · rw [hks]; rw [hP] at hbox; exact hbox
    · intro p' hp'
      rw [hks] at hp'
      have h := hpc.copy0 i hi hf p' (by rw [hP]; exact hp')
      simp only [pcT] at h
      rw [hmat] at h
      exact h
  · -- strip
    simp only [pieceShape, hf, Prod.mk.injEq] at hshape
    obtain ⟨hp1, hp2⟩ := hshape
    obtain ⟨hx, hstrip⟩ := hpc.strip i hi hf
    rw [hp1, hp2, kind_shoreKind hQ1 hmk, parW_succ]
    simp only [List.map_cons, List.map_nil, slotL_kind, slotL_rem, hrem _ hx]
    simp only [tagSize, hf] at hbox
    refine Q.mem_nc_strip Mi hQ W _ hx _ ?_ ?_
    · rw [hP] at hbox; exact hbox
    · intro a ha l hl c hc p' hp'
      have h := hstrip a ha l (by rw [hP]; exact hl) c hc p' (by rw [hP]; exact hp')
      simp only [pcT] at h
      rw [hmat, hP] at h
      exact h
  · -- decoder piece
    simp only [pieceShape, hf, Prod.mk.injEq] at hshape
    obtain ⟨hp1, hp2⟩ := hshape
    obtain ⟨hj, hsh, hdecE⟩ := hpc.dec i hi hf
    have hDmem : R.decoders.getD (Pq.tag i).2.2.1 default ∈ R.decoders := getD_mem_of_lt hj default
    obtain ⟨hDold, hDlet⟩ := (pcOK_facts hpcOK).2 _ hDmem
    rw [hp1, hp2, kind_shoreKind hQ1 hmk, parW_succ, List.map_map, ← hsh]
    have hwd : (R.decoders.getD (Pq.tag i).2.2.1 default).2.2.1.map (slotL ∘ fun a => 2 * Pq.rem a + 1) =
        (R.decoders.getD (Pq.tag i).2.2.1 default).2.2.1.map fun a => ELtr.rem (Pq.rem a + 1) :=
      List.map_congr_left fun a _ => slotL_rem _
    rw [hwd]
    have hT := ((Q.family (siteKinds DL DR)).nc Mi).adj (hdec _ hDmem)
    have hsz : eszL (Q.family (siteKinds DL DR)).sz
        ((R.decoders.getD (Pq.tag i).2.2.1 default).2.2.1.map fun a => ELtr.rem (Pq.rem a + 1)) =
        wdim R (R.decoders.getD (Pq.tag i).2.2.1 default).2.2.1 := by
      unfold eszL wdim dimsOf
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      obtain ⟨a₁, a₂⟩ := a
      simp only [Function.comp_apply]
      rw [hw, dimC, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      exact (hpc.rem a₁ (hDlet _ ha) a₂).2
    have hk1 : eszL (Q.family (siteKinds DL DR)).sz
        [.kind (shoreKind (R.decoders.getD (Pq.tag i).2.2.1 default).2.1)] = q := by
      rw [LetterFamily.eszL_one]; exact siteSz_shoreKind _
    rw [hsz, hk1] at hT
    convert hT using 1
    simp only [tagSize, hf] at hbox
    rw [hP] at hbox
    refine Boxed.ext hbox (boxed_fadj _ _ _) fun z hz p' hp' => ?_
    have h := hdecE z hz p' (by rw [hP]; exact hp')
    simp only [pcT] at h
    rw [hmat, evenAug_mat_old s lay A hDold] at h
    rw [h, fadj_lt hz hp']
  · -- counit
    simp only [pieceShape, hf, Prod.mk.injEq] at hshape
    obtain ⟨hp1, hp2⟩ := hshape
    rw [hp1, hp2, kind_shoreKind hQ1 hmk]
    simp only [parW, ↓reduceIte, List.map_cons, List.map_nil, slotL_kind]
    simp only [tagSize, hf] at hbox
    refine (Q.family (siteKinds DL DR)).mem_nc_counit Mi _ (siteKinds_ones Mi _) ?_ ?_
    · rw [hks]; rw [hP] at hbox; exact hbox
    · intro p' hp'
      rw [hks] at hp'
      have h := hpc.counit i hi hf p' (by rw [hP]; exact hp')
      simp only [pcT] at h
      rw [hmat] at h
      exact h
  · omega

/-- **The interval laws of an even certificate** (Section 42 and Theorem 42.2): with the kinds the physical sites, the
letters whole
letters of the replay table with their passages, the names of the remainders, the word laws of the native class, the
checked piece roles and their laws, the native decoders and the replica test on the native maps of the mark leg. -/
theorem intervalLaws_of (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A) (hN : Q.Names nN)
    (hw : WordLaws s A ((Q.family (siteKinds DL DR)).nc Mi) nN)
    (hidx : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
    (hkinds : lay.kinds = [q, q]) (hmk : lay.mk = 0) (hok : LayOK s lay)
    (hpcOK : pcOK s lay R Pq = true) (hpc : PcLaws s lay R Pq A) (hQ1 : Pq.1 = 1)
    (hrem : ∀ x < R.letters.length, ∀ b, Pq.rem (x, b) = pieceRem nN (x, b))
    (hdec : ∀ Dd ∈ R.decoders, s.mat A Dd.2.2.2 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N
      (Dd.2.2.1.map fun a => ELtr.rem (Pq.rem a + 1)) [.kind (shoreKind Dd.2.1)])
    (hq : lay.q ^ 4 = q) (hHT : ReplicaHeadTail DL lay.q hq) :
    IntervalLaws s lay A ((Q.family (siteKinds DL DR)).nc Mi) nN where
  sizes := ⟨hw.szRem, fun k => (siteSz_eq_getD k).trans (by rw [EvenLayout.kd, hkinds])⟩
  ok := hok
  replica := hq.trans (by rw [EvenLayout.kd, hmk, hkinds]; rfl)
  blockIdx := hidx
  blockTgt := hw.blockTgt
  blockSize := hw.blockSize
  blockN := hw.blockN
  piece := Q.piece_mem Mi hQ W hw.szRem hmk hpcOK hpc hQ1 hrem hdec
  unitName := fun _ hi hi0 _ hF => Q.unitName (siteKinds DL DR) Mi hN hi hi0 hF
  headTail := by rw [hmk]; exact Q.headTail_of_replica Mi hHT
  headTail₂ := by rw [hmk, EvenLayout.P, EvenLayout.kd, hmk, hkinds]; exact Q.headTail₂_of_replica Mi hHT

end RemData

end SymPlGH.Decision.Even.Exist
