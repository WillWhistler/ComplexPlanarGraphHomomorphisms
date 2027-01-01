module

public import SymPlGH.Decision.Even.Exist.WordModel

/-!
# The listed checks of an even certificate in its slot model

Theorem 42.2 (the finite tests of Lemma 43.2 hold since every transition is native, hence block
scalar by simplicity) with Section 43. In the slot model of a shape with the reference `ℂ`, no
symmetric letters, no maps `b` and the coherence queries, the word laws give the listed checks
(`listedChecksAt_of_wordLaws`): the listed matrices are readings of their sizes (`slotsRead_of_wordLaws`),
native maps between normal words at names lie in `H` (`mem_H_of_natR`), and the coherence diagrams span
the maps between the towers the tests use (`spanAt_tower`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even.Cert

/-- A shape without symmetric letters has an empty type of symmetric letters. -/
theorem isEmpty_sym {t : Shape} (hn : t.nsym = 0) : IsEmpty t.Sym := by
  unfold Shape.Sym; rw [hn]; infer_instance

/-- Every listed block belongs to the block list of some codes. -/
theorem mem_eblk_of_mem_eall {t : Shape} {x : ℕ × List ℕ × ℕ} (hx : x ∈ t.eall) : ∃ c l, x ∈ t.eblk c l := by
  unfold Shape.eall at hx
  simp only [List.mem_flatten] at hx
  obtain ⟨row, ⟨r, hr, hrow⟩, hxr⟩ := hx
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hrow
  refine ⟨c, l, ?_⟩
  simp only [Shape.eblk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some,
    List.getElem?_eq_getElem hl]
  exact hxr

variable {t : Shape} {B : ℕ → FM} {sz : ELtr → ℕ} {N : NClass sz} {nN : ℕ}
  (ha : t.ActionChecks B) (hs : ScalarRef t B) (hn : t.nsym = 0)
include ha hs hn

/-- The dimension of a code in the slot model is its code dimension. -/
theorem slot_dim (c : ℕ) : (Shape.slotModel ha).r.dim c = dimC t c := by
  rw [(Shape.slotModel_full ha).dim c]
  unfold Shape.cdim dimC
  split_ifs
  · exact hs.kdim
  · rfl

/-- The size of an object of the slot model is the product of the code dimensions of its letter
    list. -/
theorem slot_osz {X : (Shape.slotModel ha).C} {l : List ℕ} (hX : (Shape.slotModel ha).r.ol X = l) :
    (Shape.slotModel ha).r.osz X = (l.map (dimC t)).prod := by
  simp only [FlatCat.osz, szL, hX]
  congr 1
  exact List.map_congr_left fun c _ => slot_dim ha hs hn c

/-- The remainder code of a position is its code. -/
theorem rcode_eq_ocode (i : Option t.Rem) : t.rcode i = t.ocode i := by
  cases i <;> simp [Shape.rcode, Shape.ocode, hn]

/-- The letter word of the object of a remainder position is its code. -/
theorem slot_lw_rem (i : Option t.Rem) :
    lw (Shape.slotModel ha).r (rem (Shape.slotModel ha).R i) = [.rem (t.ocode i)] := by
  simp [lw, (Shape.slotModel ha).ol_rem i, rcode_eq_ocode ha hs hn]

/-- The letter word of a remainder letter is its shifted code. -/
theorem slot_lw_R (l : t.Rem) : lw (Shape.slotModel ha).r ((Shape.slotModel ha).R l) = [.rem (l.val + 1)] := by
  simp [lw, (Shape.slotModel ha).ol_R l, hn]

/-- The letter word of a normal word is its remainder code followed by reference codes. -/
theorem slot_lw_normal (i : Option t.Rem) (U : Word t.Sym) :
    ∃ n, lw (Shape.slotModel ha).r (normal (Shape.slotModel ha).R (Shape.slotModel ha).D i U) =
      [.rem (t.ocode i)] ++ List.replicate n (.rem 0) := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  obtain ⟨n, hn'⟩ := lw_real (D := (Shape.slotModel ha).D) (Shape.slotModel ha).u_eq U
  exact ⟨n, by rw [normal, lw_tensor, slot_lw_rem ha hs hn, hn']⟩

/-- The size of the object of a remainder position is its code dimension. -/
theorem slot_osz_rem (i : Option t.Rem) :
    (Shape.slotModel ha).r.osz (rem (Shape.slotModel ha).R i) = dimC t (t.ocode i) := by
  rw [slot_osz ha hs hn ((Shape.slotModel ha).ol_rem i), rcode_eq_ocode ha hs hn]; simp

/-- The size of a remainder letter is the code dimension of its shifted code. -/
theorem slot_osz_R (l : t.Rem) : (Shape.slotModel ha).r.osz ((Shape.slotModel ha).R l) = dimC t (l.val + 1) := by
  rw [slot_osz ha hs hn ((Shape.slotModel ha).ol_R l), hn]; simp

/-- The size of a normal word is the code dimension of its remainder position. -/
theorem slot_osz_normal (i : Option t.Rem) (U : Word t.Sym) :
    (Shape.slotModel ha).r.osz (normal (Shape.slotModel ha).R (Shape.slotModel ha).D i U) = dimC t (t.ocode i) := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  have h := Shape.slotModel_trivFlat ha hs hn
  rw [normal, osz_tensor' h, osz_real h, mul_one, slot_osz_rem ha hs hn]

/-- The size of the realized canonical word of a code list is its size in the shape. -/
theorem slot_osz_greal (l : List ℕ) (hl : ∀ c ∈ l, c ≤ t.nrem) :
    (Shape.slotModel ha).r.osz (real (gl (Shape.slotModel ha).R (Shape.slotModel ha).D) (t.canonG l)) = gsz t l := by
  rw [slot_osz ha hs hn ((Shape.slotModel ha).ol_greal _), gl'_canonG hn l hl, gsz]
  split_ifs with h
  · subst h; simp [dimC]
  · rfl

/-- The letter word of the realized canonical word of a code list is that list, or the reference
    code for the empty list. -/
theorem slot_lw_greal (l : List ℕ) (hl : ∀ c ∈ l, c ≤ t.nrem) :
    lw (Shape.slotModel ha).r (real (gl (Shape.slotModel ha).R (Shape.slotModel ha).D) (t.canonG l)) =
      (if l = [] then [0] else l).map .rem := by
  rw [lw, (Shape.slotModel ha).ol_greal, gl'_canonG hn l hl]

/-! ### The map tests -/

/-- **The listed matrices are readings of their sizes** (Section 43, the map tests). -/
theorem slotsRead_of_wordLaws (hbm : t.bmaps = []) (hsg : t.symGens = []) (hw : WordLaws t B N nN) :
    (Shape.slotModel ha).SlotsRead := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  have h := Shape.slotModel_trivFlat ha hs hn
  refine ⟨fun a => (IsEmpty.false a).elim, fun a => (IsEmpty.false a).elim, fun b hb => by simp [hbm] at hb, ?_, ?_, ?_⟩
  · intro i l x hx
    have hc : t.ocode i ≤ t.nrem := t.ocode_le i
    obtain ⟨hr, hcl⟩ := hw.blockSize _ hc l.val l.isLt x hx
    have hx1 : x.1 ≤ t.nrem := (hw.blockTgt _ _ x hx).trans hw.nN_le
    have hY : (Shape.slotModel ha).r.osz (normal (Shape.slotModel ha).R (Shape.slotModel ha).D (t.odec x.1)
        (t.canonS x.2.1)) = t.rows x.2.2 := by
      rw [slot_osz_normal ha hs hn, t.ocode_odec hx1, hr]
    have hX : (Shape.slotModel ha).r.osz (rem (Shape.slotModel ha).R i ⊗ (Shape.slotModel ha).R l) = t.cols x.2.2 := by
      rw [osz_tensor' h, slot_osz_rem ha hs hn, slot_osz_R ha hs hn, hcl]
    refine ⟨hY.symm, hX.symm, exists_read_of_boxed h ?_⟩
    rw [hY, hX]; exact boxed_fbox _ _ _
  · intro g hg
    have hnil : t.allSym = [] := by
      simp [Shape.allSym, hsg, Shape.swapGens, hn]
    simp [hnil] at hg
  · intro g hg
    have hc := hw.genCodes g hg
    have hX := slot_osz_greal ha hs hn g.1 fun c hcm => hc c (List.mem_append_left _ hcm)
    have hY := slot_osz_greal ha hs hn g.2.1 fun c hcm => hc c (List.mem_append_right _ hcm)
    obtain ⟨hr, hcl⟩ := hw.genSize g hg
    refine ⟨by rw [hr]; exact hY.symm, by rw [hcl]; exact hX.symm, exists_read_of_boxed h ?_⟩
    rw [hX, hY, ← hr, ← hcl]; exact boxed_fbox _ _ _

/-! ### Native maps between normal words at names lie in `H` -/

/-- **Schur's lemma at the names places native maps in `H`** (Lemma 14.20): a native map between normal words
at names (or `R₀`) is a scalar multiple of the identity between equal names and zero between different
ones, hence a member of `H`. -/
theorem mem_H_of_natR (hw : WordLaws t B N nN) (Dt : (Shape.slotModel ha).WData) {k k' : Option t.Rem}
    (hk : t.ocode k ≤ nN) (hk' : t.ocode k' ≤ nN) {U V : Word t.Sym}
    {m : normal (Shape.slotModel ha).R (Shape.slotModel ha).D k U ⟶
      normal (Shape.slotModel ha).R (Shape.slotModel ha).D k' V}
    (hm : m ∈ NatR N (Shape.slotModel ha).r _ _) : m ∈ H Dt.sym Dt.bs k U k' V := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  have h := Shape.slotModel_trivFlat ha hs hn
  obtain ⟨n₁, h₁⟩ := slot_lw_normal ha hs hn k U
  obtain ⟨n₂, h₂⟩ := slot_lw_normal ha hs hn k' V
  rw [mem_natR, h₁, h₂, N.mem_append_replicate_left_iff, N.mem_append_replicate_right_iff] at hm
  obtain ⟨c, hc⟩ := hw.schur _ _ hk hk' _ hm
  by_cases hkk : k = k'
  · subst hkk
    rw [ite_eq_left rfl] at hc
    have hterm := term_rho_mem (𝒮 := Dt.sym) (bs := Dt.bs) (i := k) (cohMap_mem Dt.sym U V)
    have e : m = c • term (R := (Shape.slotModel ha).R) (B := .empty) (ρ_ (rem (Shape.slotModel ha).R k)).hom
        (cohMap (d := (Shape.slotModel ha).d) U V) := by
      apply (Shape.slotModel ha).r.read_injective
      rw [map_smul, hc, term_rho, read_whiskerLeft' h, read_comp' h, read_cohMap h, read_leftUnitor_hom h,
        osz_real h, slot_osz_rem ha hs hn]
      simp only [real, osz_tensor' h, osz_unit' h, osz_real h, mul_one]
      rw [fmul_fid_left (boxed_fid 1), fkron_fid, mul_one]
    rw [e]
    exact Submodule.smul_mem _ c hterm
  · have hne : t.ocode k ≠ t.ocode k' := fun he => hkk (by rw [← t.odec_ocode k, he, t.odec_ocode])
    rw [ite_eq_right hne] at hc
    have : m = 0 := (Shape.slotModel ha).r.read_injective (by rw [hc, map_zero])
    rw [this]
    exact Submodule.zero_mem _

/-! ### Native blocks, generators and encodings -/

/-- **The blocks of the decompositions read from the shape are native.** -/
theorem block_natR (hw : WordLaws t B N nN) {Dt : (Shape.slotModel ha).WData} (hD : Dt.Matches)
    (i : Option t.Rem) (l : t.Rem) : ∀ x ∈ Dt.E.blocks i l, x.2.2 ∈ NatR N (Shape.slotModel ha).r _ _ := by
  intro x hx
  obtain ⟨e, he, h1, -, h3⟩ := Model.exists_rel_of_forall₂ (hD.blocks i l) x hx
  have he1 := hw.blockTgt _ _ e he
  obtain ⟨n, hn'⟩ := slot_lw_normal ha hs hn x.1 x.2.1
  rw [mem_natR, h3, lw_tensor, slot_lw_rem ha hs hn, slot_lw_R ha hs hn, hn', N.mem_append_replicate_right_iff, h1,
    t.ocode_odec (he1.trans hw.nN_le)]
  exact hw.blockN _ (t.ocode_le i) l.val l.isLt e he

/-- **The generators of the whole category read from the shape are native.** -/
theorem gen_natR (hw : WordLaws t B N nN) {Dt : (Shape.slotModel ha).WData} (hD : Dt.Matches)
    {X Y : Word (t.Sym ⊕ t.Rem)} {g : real (gl (Shape.slotModel ha).R (Shape.slotModel ha).D) X ⟶
      real (gl (Shape.slotModel ha).R (Shape.slotModel ha).D) Y} (hg : g ∈ Dt.G X Y) :
    g ∈ NatR N (Shape.slotModel ha).r _ _ := by
  obtain ⟨e, he, hX, hY, hr⟩ := (hD.G X Y g).1 hg
  subst hX hY
  have hc := hw.genCodes e he
  rw [mem_natR, hr, slot_lw_greal ha hs hn e.1 fun c hcm => hc c (List.mem_append_left _ hcm),
    slot_lw_greal ha hs hn e.2.1 fun c hcm => hc c (List.mem_append_right _ hcm)]
  have key : ∀ {X Y : List ℕ}, t.mat B e.2.2 ∈ N.N (X.map .rem) (Y.map .rem) →
      t.mat B e.2.2 ∈ N.N ((if X = [] then [0] else X).map .rem) ((if Y = [] then [0] else Y).map .rem) := by
    intro X Y h'
    by_cases hX : X = []
    · subst hX
      by_cases hY : Y = []
      · subst hY
        exact N.mem_cons_unit_left (N.mem_cons_unit_right h')
      · rw [ite_eq_right hY]
        exact N.mem_cons_unit_left h'
    · rw [ite_eq_right hX]
      by_cases hY : Y = []
      · subst hY
        exact N.mem_cons_unit_right h'
      · rw [ite_eq_right hY]
        exact h'
  exact key (hw.genN e he)

/-- The targets of the reached remainders are names or `R₀`. -/
theorem ocode_le_of_reached (hw : WordLaws t B N nN) {Dt : (Shape.slotModel ha).WData} (hD : Dt.Matches)
    {i : Option t.Rem} (hi : Reached Dt.E i) : t.ocode i ≤ nN := by
  rcases hi with rfl | ⟨j, l, x, hx, rfl⟩
  · exact Nat.zero_le _
  · obtain ⟨e, he, hxe, -⟩ := Model.exists_rel_of_forall₂ (hD.blocks j l) x hx
    have he1 := hw.blockTgt _ _ e he
    rw [hxe, t.ocode_odec (he1.trans hw.nN_le)]
    exact he1

/-! ### The spanning of the towers -/

/-- **The coherence diagram spans the maps between the towers** that the tests use. -/
theorem spanAt_tower (hq : t.queries = queriesOf t.nrem t.catGens) (Dt : (Shape.slotModel ha).WData)
    {m n : ℕ} (hmn : (m = 0 ∧ n = 0) ∨ ∃ e ∈ t.catGens, m = lcount t.nrem e.1 ∧ n = lcount t.nrem e.2.1) :
    (Shape.slotModel ha).SpanAt Dt (towerS m .empty) (towerS (n + 1) .empty) := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  have h := Shape.slotModel_trivFlat ha hs hn
  obtain ⟨f, hf, hr⟩ := tv_cohT (Shape.slotModel ha) m n
  have hfr := hr h
  have hmem : f ∈ (Shape.slotModel ha).lvals (towerS m .empty) (towerS (n + 1) .empty) := by
    unfold Model.lvals
    refine List.mem_flatMap.2 ⟨cohQ m n, ?_, ?_⟩
    · rw [hq]
      rcases hmn with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)
    · rw [ite_eq_left ⟨canonS_encW_towerN m, canonS_encW_towerN (n + 1)⟩]
      refine List.mem_filterMap.2 ⟨encT (cohT m n), List.mem_singleton_self _, ?_⟩
      rw [decT_encT, Option.bind_some, hf]
      exact (Shape.slotModel ha).atUV_eq.2 rfl
  intro σ _
  have hb := read_boxed h σ
  rw [osz_real h, osz_real h] at hb
  have e : σ = ((Shape.slotModel ha).r.read σ 0 0) • f := by
    apply (Shape.slotModel ha).r.read_injective
    rw [map_smul, hfr]
    refine Boxed.ext hb ((boxed_fid 1).smul _) fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simp [fid]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-! ### The listed checks -/

/-- **The decompositions read from the shape are isometric** (Lemma 43.2, from the isometry laws). -/
theorem isometric_of_wordLaws (hw : WordLaws t B N nN) (hS : (Shape.slotModel ha).SlotsRead) :
    (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  have h := Shape.slotModel_trivFlat ha hs hn
  intro i l
  unfold IsIsometryList
  apply (Shape.slotModel ha).r.read_injective
  rw [read_id' h, osz_tensor' h, slot_osz_rem ha hs hn, slot_osz_R ha hs hn,
    ← hw.iso _ (t.ocode_le i) l.val l.isLt, map_list_sum, List.map_map]
  show (((t.eblk (t.ocode i) l.val).map _).map _).sum = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hr := (Shape.slotModel ha).read_ofR (hS.block i l e he).2.2
  have he1 := (hw.blockTgt _ _ e he).trans hw.nN_le
  simp only [Function.comp_apply]
  have hadj : ∀ {X Y : (Shape.slotModel ha).C} (f : X ⟶ Y), (Shape.slotModel ha).r.read
      ((Shape.slotModel ha).d.adjoint f) = fadj ((Shape.slotModel ha).r.osz Y) ((Shape.slotModel ha).r.osz X)
        ((Shape.slotModel ha).r.read f) := fun f => by
    rw [(Shape.slotModel ha).r.read_adjoint]; rfl
  rw [read_comp' h, hadj, hr, slot_osz_normal ha hs hn, t.ocode_odec he1, osz_tensor' h, slot_osz_rem ha hs hn,
    slot_osz_R ha hs hn]

/-- **The listed checks of Lemma 43.2 from the word laws** (Lemma 14.20): in the slot model of a shape with the
reference `ℂ`, no symmetric letters, no maps `b` and the coherence queries, data satisfying the word laws
pass every listed check. -/
theorem listedChecksAt_of_wordLaws (hbm : t.bmaps = []) (hsg : t.symGens = [])
    (hq : t.queries = queriesOf t.nrem t.catGens) (hw : WordLaws t B N nN) :
    (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt := by
  have : IsEmpty t.Sym := isEmpty_sym hn
  have h := Shape.slotModel_trivFlat ha hs hn
  have hu : (Shape.slotModel ha).r.u = 0 := (Shape.slotModel ha).u_eq
  have hsz : ∀ c, sz (.rem c) = (Shape.slotModel ha).r.dim c := fun c => (hw.szRem c).trans (slot_dim ha hs hn c).symm
  have hS := slotsRead_of_wordLaws ha hs hn hbm hsg hw
  have hD := Model.slotDt_matches hS
  have hblk := block_natR ha hs hn hw hD
  have hword : ∀ i l, ∀ x ∈ (Shape.slotModel ha).slotDt.E.blocks i l, x.2.1 = .empty := by
    intro i l x hx
    obtain ⟨e, he, -, h2, -⟩ := Model.exists_rel_of_forall₂ (hD.blocks i l) x hx
    rw [h2, hw.blockWord _ _ e he]
    show t.wS (decW [0]) = _
    rw [show decW [0] = .empty from decW_encW .empty]; rfl
  have hnil : t.allSym = [] := by simp [Shape.allSym, hsg, Shape.swapGens, hn]
  have hbs : ∀ {i j : Option t.Rem}, IsEmpty ((Shape.slotModel ha).slotDt.bs.idx i j) := fun {i j} =>
    ⟨fun x => by have := x.2.1; simp [hbm] at this⟩
  -- the spanning of the tested pairs
  have hsp : (Shape.slotModel ha).SpanChecks (Shape.slotModel ha).slotDt := by
    refine Model.spanChecks_of hD fun p hp => ?_
    simp only [Model.hpairs, hbm, List.map_nil, List.mem_flatMap, List.mem_singleton] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    simp only [Model.needed, hbm, hnil, List.flatMap_nil, List.map_nil, List.nil_append, List.append_nil,
      List.mem_append, List.mem_flatMap, List.mem_map] at hp'
    rcases hp' with ⟨x, hx, y, hy, rfl⟩ | ⟨e, he, i, -, q, hq0, q', hq', rfl⟩
    · obtain ⟨c, l, hxc⟩ : ∃ c l, x ∈ t.eblk c l := mem_eblk_of_mem_eall hx
      obtain ⟨c', l', hyc⟩ : ∃ c l, y ∈ t.eblk c l := mem_eblk_of_mem_eall hy
      have ex : t.canonS x.2.1 = towerS 0 .empty := by
        rw [hw.blockWord _ _ x hxc]; exact canonS_encW_towerN 0
      have ey : t.canonS y.2.1 = towerS 0 .empty := by
        rw [hw.blockWord _ _ y hyc]; exact canonS_encW_towerN 0
      rw [ex, ey]
      exact spanAt_tower ha hs hn hq _ (Or.inl ⟨rfl, rfl⟩)
    · rw [enc_word _ _ hword _ _ _ q hq0, enc_word _ _ hword _ _ _ q' hq', nlet_canonG hn, nlet_canonG hn]
      exact spanAt_tower ha hs hn hq _ (Or.inr ⟨e, he, rfl, rfl⟩)
  -- the tests of appending
  have ch : AppendChecks (Shape.slotModel ha).slotDt.sym (Shape.slotModel ha).slotDt.bs
      (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E (Shape.slotModel ha).slotDt.gens := by
    refine ⟨⟨fun a => (IsEmpty.false a).elim, fun a => (IsEmpty.false a).elim⟩, ?_, fun a => (IsEmpty.false a).elim,
      genSpaces_generatedBy _ _, fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim, fun b => (IsEmpty.false b).elim, ?_,
      fun _ _ _ b => (IsEmpty.false b).elim, fun a => (IsEmpty.false a).elim, ?_⟩
    · exact isometric_of_wordLaws ha hs hn hw hS
    · intro i m x hx y hy
      refine mem_H_of_natR ha hs hn hw _ ?_ ?_ (natR_comp N h hsz (natR_adjoint N h hsz (hblk i m x hx))
        (hblk i m y hy))
      · exact ocode_le_of_reached ha hs hn hw hD (Or.inr ⟨i, m, x, hx, rfl⟩)
      · exact ocode_le_of_reached ha hs hn hw hD (Or.inr ⟨i, m, y, hy, rfl⟩)
    · intro l U V g hg
      obtain ⟨e, he, -⟩ := hg
      simp [hnil] at he
  refine Model.listed_of_appendChecks hS hD hsp ch fun X Y g hg => ⟨fun a => (IsEmpty.false a).elim, ?_⟩
  intro i hi q₀ hq₀ q₀' hq₀'
  have henc := enc_natR N h hsz hu (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E hblk
  refine mem_H_of_natR ha hs hn hw _ (ocode_le_of_reached ha hs hn hw hD (enc_reached _ _ _ hi q₀ hq₀))
    (ocode_le_of_reached ha hs hn hw hD (enc_reached _ _ _ hi q₀' hq₀')) ?_
  exact natR_comp N h hsz (natR_adjoint N h hsz (henc _ _ _ q₀ hq₀))
    (natR_comp N h hsz (natR_whiskerLeft N h hsz _ (gen_natR ha hs hn hw hD hg)) (henc _ _ _ q₀' hq₀'))

end SymPlGH.Decision.Even.Exist
