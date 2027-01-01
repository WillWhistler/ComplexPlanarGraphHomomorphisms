module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartArc
public import SymPlGH.Paper.Section14DiscLinkedBlocks

/-!
# The coupon at a variable, from the block shape of the legs (Lemma 14.36)

The conditions `ReaderBand` and `ReaderNear` pass to larger expressions (`readerBand_mono`, `readerNear_mono`), and in
a typed expression of the block shape `ReaderBlock` every variable lies within one band of a coupon
(`readerNear_block`, `readerNear_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Near

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {f g : CExpr S} {o o' : ℕ} {x y : ℕ × ℕ}

theorem readerBand_mono (h : ReaderBand W f o x y)
    (hP : ∀ u ∈ compPairs W f o, u ∈ compPairs W g o') : ReaderBand W g o' x y := by
  obtain ⟨T,Sr,hm,hj⟩ := h
  exact ⟨T,Sr,hP _ hm,hj⟩

theorem readerNear_mono (h : ReaderNear W f o x)
    (hL : ∀ u ∈ leavesFrom f o, u ∈ leavesFrom g o')
    (hP : ∀ u ∈ compPairs W f o, u ∈ compPairs W g o') : ReaderNear W g o' x := by
  obtain ⟨hx,w,k,hm,hj⟩ := h
  exact ⟨hx,w,k,hL _ hm,hj.imp (fun h => readerBand_mono h hP) (fun h => readerBand_mono h hP)⟩

private theorem reader_get_both {T Sr : List (ℕ × ℕ)} {z : ℕ × ℕ} (hz : z ∈ T)
    (he : T.length = Sr.length) :
    ∃ w ∈ Sr, ∃ j : ℕ, T[j]? = some z ∧ Sr[j]? = some w := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hz
  have hj' : j < Sr.length := he ▸ (List.getElem?_eq_some_iff.mp hj).choose
  exact ⟨Sr[j], List.getElem_mem .., j, hj, List.getElem?_eq_getElem hj'⟩

end Near

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The block shape needed to find the coupon at a variable. Which legs are chosen as readers is immaterial. -/
def ReaderBlock (c : CExpr P.R.signature) : Prop :=
  ∃ (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word),
    LegForm Cat ws lg ∧ c = Cat.wrapOcc ws lg k u v

theorem readerLeg_ports {lg : ℕ → Letter → CExpr P.R.signature} (hf : LegForm Cat ws lg)
    (W : WordProgram) : ∀ (u : Word) (off vb o : ℕ) {x : ℕ × ℕ} {m : ℕ},
      (x,m) ∈ varLetters (Cat.readsAt ws lg off u) vb o →
      x.2 = 1 ∧ x ∈ (runTgt W (Cat.readsAt ws lg off u) o).map Prod.fst ∧
        (x.1,0) ∈ (runSrc W (Cat.readsAt ws lg off u) o).map Prod.fst
  | [], _, _, _, _, _, hx => by simp [PlusCatalogue.readsAt, varLetters] at hx
  | a::u, off, vb, o, x, m, hx => by
      simp only [PlusCatalogue.readsAt, varLetters, runTgt, runSrc, List.map_append] at hx ⊢
      rcases List.mem_append.mp hx with hx|hx
      · suffices x.2 = 1 ∧ x ∈ (runTgt W (lg off a) o).map Prod.fst ∧
            (x.1,0) ∈ (runSrc W (lg off a) o).map Prod.fst from
          ⟨this.1, List.mem_append_left _ this.2.1, List.mem_append_left _ this.2.2⟩
        rcases hf off a with e|e|e <;> rw [e] at hx ⊢
        · simp [varLetters] at hx
          rw [hx.1]
          simp [runSrc, runTgt, lettersAt, List.range_one]
        · simp [varLetters, List.range_one] at hx
          rw [hx.1]
          simp [runSrc, runTgt, lettersAt, List.range_one]
        · simp [varLetters] at hx
      · obtain ⟨h,ht,hs⟩ := readerLeg_ports hf W u (off+1) _ _ hx
        exact ⟨h, List.mem_append_right _ ht, List.mem_append_right _ hs⟩

theorem readerNear_block {c : CExpr P.R.signature} {U V : List (Fin P.R.letters)}
    (h : ReaderBlock Cat ws c) (ht : CExpr.Typed P.X (Cat.plusProgram ws) c U V) (vb o : ℕ)
    {x : ℕ × ℕ} {m : ℕ} (hv : (x,m) ∈ varLetters c vb o) : ReaderNear (Cat.plusProgram ws) c o x := by
  obtain ⟨lg,k,u,v,hf,rfl⟩ := h
  obtain ⟨M,h1,h23⟩ := typed_comp_inv ht
  obtain ⟨N,h2,h3⟩ := typed_comp_inv h23
  let W := Cat.plusProgram ws
  let L := Cat.readsAt ws lg 0 u
  let R := Cat.readsAt ws lg u.length v
  let K : CExpr P.R.signature := .occ k
  let j := o + leafCount L
  let j' := j + leafCount K
  have hleaf : (j,K) ∈ leavesFrom (Cat.wrapOcc ws lg k u v) o := by
    simp only [PlusCatalogue.wrapOcc, leavesFrom]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
  simp only [PlusCatalogue.wrapOcc, varLetters, List.mem_append] at hv
  rcases hv with hv | hv | hv
  · obtain ⟨hx,ht,-⟩ := readerLeg_ports Cat ws hf W u 0 vb o hv
    have he : ((runTgt W L o).map Prod.fst).length = ((runSrc W K j).map Prod.fst).length := by
      simp only [List.length_map]
      exact (typed_lengths _ o h1).2.trans (typed_lengths _ j h2).1.symm
    obtain ⟨w,hw,i,hi,hj⟩ := reader_get_both ht he
    have ew : w.1 = j := by
      simp only [K, runSrc, lettersAt, List.map_map, List.mem_map, Function.comp_apply] at hw
      obtain ⟨p,-,ep⟩ := hw
      rw [← ep]
    refine ⟨hx,w,k,by rw [ew]; exact hleaf,Or.inl ?_⟩
    refine ⟨(runTgt W L o).map Prod.fst,(runSrc W K j).map Prod.fst,?_,i,hi,hj⟩
    exact List.mem_cons_self
  · simp [varLetters] at hv
  · obtain ⟨hx,-,hs⟩ := readerLeg_ports Cat ws hf W v u.length _ j' hv
    have he : ((runSrc W R j').map Prod.fst).length = ((runTgt W K j).map Prod.fst).length := by
      simp only [List.length_map]
      exact (typed_lengths _ j' h3).1.trans (typed_lengths _ j h2).2.symm
    obtain ⟨w,hw,i,hi,hj⟩ := reader_get_both hs he
    have ew : w.1 = j := by
      simp only [K, runTgt, List.map_map, List.mem_map, Function.comp_apply] at hw
      obtain ⟨p,-,ep⟩ := hw
      rw [← ep]
    refine ⟨hx,w,k,by rw [ew]; exact hleaf,Or.inr ?_⟩
    refine ⟨(runTgt W K j).map Prod.fst,(runSrc W R j').map Prod.fst,?_,i,hj,hi⟩
    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

theorem readerNear_blocks {c : CExpr P.R.signature} {U V : List (Fin P.R.letters)}
    (h : BlocksOf (P := P) (ReaderBlock Cat ws) c) (ht : CExpr.Typed P.X (Cat.plusProgram ws) c U V)
    (vb o : ℕ) {x : ℕ × ℕ} {m : ℕ} (hv : (x,m) ∈ varLetters c vb o) : ReaderNear (Cat.plusProgram ws) c o x := by
  induction h generalizing U V vb o with
  | identity | cup | cap | table => simp [varLetters] at hv
  | block h => exact readerNear_block Cat ws h ht vb o hv
  | comp _ _ ihf ihg =>
    obtain ⟨M,hf,hg⟩ := typed_comp_inv ht
    rw [varLetters,List.mem_append] at hv
    rcases hv with hv|hv
    · exact readerNear_mono (ihf hf _ _ hv) (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
    · exact readerNear_mono (ihg hg _ _ hv) (fun _ h => List.mem_append_right _ h)
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
  | tensor _ _ ihf ihg =>
    obtain ⟨U₁,U₂,V₁,V₂,-,-,hf,hg⟩ := typed_tensor_inv ht
    rw [varLetters,List.mem_append] at hv
    rcases hv with hv|hv
    · exact readerNear_mono (ihf hf _ _ hv) (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_append_left _ h)
    · exact readerNear_mono (ihg hg _ _ hv) (fun _ h => List.mem_append_right _ h)
        (fun _ h => List.mem_append_right _ h)


end SymPlGH.Paper.Section14Composite
