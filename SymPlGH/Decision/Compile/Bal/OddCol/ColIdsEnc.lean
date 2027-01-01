module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColIds

/-!
# The identities of the encoding of the column part

Section 43 with Theorem 44.2, completeness direction. At a shape read in balanced data with
the declared slots of the odd branch and the appended slots of a column table (the setting of `ColIds`), the
identities of the column part other than the rows hold:

* the columns are fixed by the projections of their words (`idOK_colFixReq`) and the unit laws of the projections
  hold (`idOK_unitPReq`);
* the identities of the branch: the sizes of the encodings of the carriers, the decoded unitor identities at the
  reference, the size of `η̂`, the sizes of the encodings of the sorts and their isometry identities (`idOK_oddMore`);
* the size identities of the layout and the column identity of the decoding slot (`idOK_blkSz`, `idOK_decCol`);
* the intertwining identities of the images of the carrier cups (`idOK_intwReqW`) and the decoding identity of the
  tested word (`idOK_decReqC`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.RowsTok SymPlGH.Decision.Compile.Bal.RowsEnc SymPlGH.Decision.Compile.Bal.RowsRd
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.Spaces.Words

/-- **The value of an identity that holds**: both sides evaluate with the same sizes, equal on their box. -/
theorem idOK_val {s : Shape} {A : ℕ → FM} {e : List MTok × List MTok} (h : s.IdOK A e)
    {v w : ℕ × ℕ × FM} (hv : Ev (s.mat A) s.rows s.cols e.1 v) (hw : Ev (s.mat A) s.rows s.cols e.2 w) :
    v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ fbox v.1 v.2.1 v.2.2 = fbox w.1 w.2.1 w.2.2 := by
  obtain ⟨r, c, F, G, h1, h2, h3⟩ := h
  rw [mres_of_ev hv] at h1
  rw [mres_of_ev hw] at h2
  simp only [Option.some.injEq] at h1 h2
  subst h1 h2
  exact ⟨rfl, rfl, h3⟩

/-- The columns of the layout: their slots and the codes of their words. -/
theorem mem_layColsC {N k : ℕ} {cols : List (List ℕ × FM)} {a : ℕ × List ℕ} (ha : a ∈ layColsC N k cols) :
    ∃ i < cols.length, a = (N + k + 6 + i, (cols.getD i ([], 0)).1) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hp
  refine ⟨p.2, hi, ?_⟩
  rw [List.getD_eq_getElem _ _ hi, ← hx]

/-- A slot token that evaluates fixes the sizes and the matrix of the slot. -/
theorem ev_slot_facts {s : Shape} {A : ℕ → FM} {k r c : ℕ} {F : FM}
    (E : Ev (s.mat A) s.rows s.cols [(0, k, 0)] (r, c, F)) :
    s.rows k = r ∧ s.cols k = c ∧ s.mat A k = F := by
  have e := ev_unique (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) k 0) E
  simp only [Prod.mk.injEq] at e
  exact e

/-- The size of a single code is the dimension of its letter. -/
theorem csz_single (s : Shape) (c : ℕ) : s.csz [c] = s.cdim c := by
  simp [Shape.csz, szL]

section Enc

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s.dims.length) (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ s.dims.length)

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht hcols

/-- The codes of every column of the flat table are nonzero and within the listed letters. -/
theorem col_codes_getD {i : ℕ} (hi : i < T.cols.length) : ∀ c ∈ (T.cols.getD i ([], 0)).1, c ≠ 0 ∧ c ≤ s.dims.length :=
  hcols _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)

/-- **The columns are fixed by the projections of their words** (`colFixReq`). -/
theorem idOK_colFixReq : ∀ e ∈ colFixReq s (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
  have hc := col_codes_getD hB T hsl ht hcols hi
  have hok : ActOK (s := s) (olc (T.cols.getD i ([], 0)).1) := by
    refine hB.actOK fun c hcc => ?_
    unfold olc at hcc
    split_ifs at hcc
    · rw [List.mem_singleton.1 hcc]; exact Nat.zero_le _
    · exact (hc c hcc).2
  have EP := tFP_ev hB.model hB.kpos (olc (T.cols.getD i ([], 0)).1) (olc_ne _) hok
  have EC := ev_col hB T hsl hi
  have hmem : T.cols.getD i ([], 0) ∈ T.cols := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have E := ev_mul EP EC 0 0
  rw [List.append_assoc] at E
  refine Shape.idOK_of_ev E EC ?_
  exact congrArg _ (T.col_fix _ hmem)

/-- **The unit laws of the projections hold** (`unitPReq`). -/
theorem idOK_unitPReq : ∀ e ∈ unitPReq s (colLay T s N s.kdim), s.IdOK A e :=
  Shape.idOK_unitPReq hB.kpos hB.actionChecks (basisOK_tab T hsl) (eta_facts hB T hsl ht) hB.actSz
    fun a ha c hc => by
      obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
      exact (col_codes_getD hB T hsl ht hcols hi c hc).2

/-- **The identities of the branch hold** (`oddMore`): the sizes of the encodings of the carriers, the decoded unitor
identities at the reference, the size of `η̂`, and the sizes and isometry identities of the encodings of the sorts. -/
theorem idOK_oddMore {iota' : OddSort (2 ^ (cc.1 + 1)) → FM} (hdecl : s.SlotsAt A 0 (oddDecl cc iota'))
    (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota' y))
    (hiso : ∀ y, fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc) (fadj (litQ cc ^ sortK cc y) (litQ cc) (iota' y))
      (iota' y) = fid (litQ cc)) :
    ∀ e ∈ oddMore cc s (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  have hb := basisOK_tab T hsl
  have heta := eta_facts hB T hsl ht
  have h0 := hB.actSz 0 (Nat.zero_le _)
  simp only [OddPal.oddMore, colLay, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false, iotaIds] at he
  rcases he with ((⟨i, hi, rfl⟩ | rfl | rfl | rfl) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · obtain ⟨b, rfl⟩ : ∃ b : Bool, i = b.toNat := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    rw [sortJ_litLC, sortW_litLC]
    obtain ⟨h1, h2, -⟩ := ev_slot_facts (ev_j hB T hsl b)
    exact Shape.idOK_sizeId (by rw [h1, csz_single, hB.dimU]) h2
  · exact Shape.idOK_luId hB.kpos hB.actionChecks hb h0 h0 (Nat.zero_le _) heta
      (by rw [heta.1, Shape.cdim_zero])
  · exact Shape.idOK_ruId hB.kpos hB.actionChecks hb h0 h0 (Nat.zero_le _) heta
      (by rw [heta.1, Shape.cdim_zero])
  · exact Shape.idOK_sizeId heta.1 heta.2.1
  · have hy := sortIdx_sortOfIdx (cc := cc) hi
    obtain ⟨h1, h2, -⟩ := iota_facts hdecl hiota (sortOfIdx cc i)
    rw [show iotaSlot cc (sortOfIdx cc i) = (oddGensC cc).length + i by rw [iotaSlot, hy]] at h1 h2
    exact Shape.idOK_sizeId (by rw [h1, sortK_sortOfIdx hi]) h2
  · have hy := sortIdx_sortOfIdx (cc := cc) hi
    obtain ⟨h1, h2, h3⟩ := iota_facts hdecl hiota (sortOfIdx cc i)
    rw [show iotaSlot cc (sortOfIdx cc i) = (oddGensC cc).length + i by rw [iotaSlot, hy]] at h1 h2 h3
    have E : ev [(0, (oddGensC cc).length + i, 0)] (litQ cc ^ sortK cc (sortOfIdx cc i), litQ cc,
        iota' (sortOfIdx cc i)) := ev_congr (ev_mat _ 0) (by rw [h1, h2, h3])
    exact Shape.idOK_of_ev (ev_mul (ev_adj E 0 0) E 0 0) (ev_id _ 0) (by rw [hiso])

/-- **The size identities of the layout hold** (`blkSz`). -/
theorem idOK_blkSz : ∀ e ∈ blkSz s (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
    have hc := col_codes_getD hB T hsl ht hcols hi
    obtain ⟨h1, h2, -⟩ := ev_slot_facts (ev_col hB T hsl hi)
    refine Shape.idOK_sizeId ?_ h2
    rw [h1, gl'_canonG hc, hB.szL_eq]
  · have hb := basisOK_tab T hsl
    exact Shape.idOK_sizeReq (fun i hi => ⟨(hb i hi).2.1, (hb i hi).2.2⟩) hB.actSz e he

include hc_l in
/-- **The column identity of the decoding slot holds.** -/
theorem idOK_decCol : s.IdOK A (colId (colLay T s N s.kdim).1.2.1
    (s.csz (s.gl' (s.canonG (colLay T s N s.kdim).toRows.2.2.1)))) := by
  have hX : (colLay T s N s.kdim).toRows.2.2.1 = List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false) := by
    show litCodes (litLC cL N s.kdim) (List.replicate (2 * 2 ^ (cc.1 + 1)) 0) = _
    have h := litCodes_litLC cL N s.kdim (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
    rw [List.map_replicate, List.map_replicate] at h
    exact h
  have hv : ∀ c ∈ List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false), c ≠ 0 ∧ c ≤ s.dims.length := fun c hc => by
    rw [List.eq_of_mem_replicate hc]; exact hc_l false
  have hne : List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false) ≠ [] := by
    simp only [ne_eq, List.replicate_eq_nil_iff]; positivity
  obtain ⟨-, h2, -⟩ := ev_slot_facts (ev_dec hB T hsl)
  refine Shape.idOK_colId ?_
  show s.cols (N + s.kdim + 3) = _
  rw [hX, gl'_canonG hv, olc_of_ne hne, h2, hB.szL_eq]

end Enc

/-- The pull back `ι_{L,0} ⊗ ι_{L,0}` of the tested word as the tensor isometry of `V_{L,0} V_{L,0}`. -/
theorem carIso_eS {cc : CycCode} [NeZero cc.2.2.1] {iota : OddSort (2 ^ (cc.1 + 1)) → FM}
    (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y)) :
    carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) (wT (sortO cc) [eS, eS]) = testedPull cc iota := by
  simp only [wT, carIso, carWord, sortEnc, Sum.elim_inl]
  have e1 : SymPlGH.Decision.Diagram.wsize (carNL cc) (sortEW cc (Sum.inl eS)) = litQ cc ^ sortK cc eS := by
    rw [wsC_sortEW, card_litC]
  have e2 : oddNL cc (sortO cc eS) = litQ cc := card_litC
  simp only [SymPlGH.Decision.Diagram.wsize, e1, e2]
  rw [fkron_one_right (hiota eS)]
  simp only [Nat.mul_one]
  rfl

/-! ### The images and the decoding -/

section EncDecl

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s.dims.length) (hdecl : s.SlotsAt A 0 (oddDecl cc iota))

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht hc_l hdecl

/-- **The intertwining identities of the image of a carrier cup hold** (Rows (I)). -/
theorem idOK_intw_cup (b : Bool) :
    s.IdOK A ([(0, N + s.kdim + 4 + b.toNat, 0)] ++ encLit s (litLC cL N s.kdim) (N + s.kdim) [] ++ [(2, 0, 0)],
        encLit s (litLC cL N s.kdim) (N + s.kdim) ([b, !b].map Bool.toNat) ++ [(0, (cupOf cc b).1, 0), (2, 0, 0)]) ∧
      s.IdOK A ([(0, N + s.kdim + 4 + b.toNat, 0), (4, 0, 0)] ++
          encLit s (litLC cL N s.kdim) (N + s.kdim) ([b, !b].map Bool.toNat) ++ [(2, 0, 0)],
        encLit s (litLC cL N s.kdim) (N + s.kdim) [] ++ [(0, (cupOf cc b).1, 0), (4, 0, 0), (2, 0, 0)]) := by
  have hX : ev (encLit s (litLC cL N s.kdim) (N + s.kdim) []) (Db.dimU 0, 1, etaV Db.F) := by
    have E := ev_encLit hB T hsl ht hc_l []
    exact ev_sizes E (by simp [olc, szL]) (by simp)
  have hY : ev (encLit s (litLC cL N s.kdim) (N + s.kdim) ([b, !b].map Bool.toNat))
      (szL Db.dimU [cL b, cL (!b)], litQ cc * litQ cc, encL Db.flatCat cL T.enc (litQ cc) (etaV Db.F) [b, !b]) := by
    have E := ev_encLit hB T hsl ht hc_l [b, !b]
    exact ev_sizes E (by rfl) (by simp [sq])
  obtain ⟨g1, g2, g3⟩ := ev_slot_facts (ev_img hB T hsl b)
  obtain ⟨t1, t2, t3⟩ := ev_slot_facts (ev_cup hdecl b)
  refine Shape.idOK_intw hX hY ⟨g1, g2⟩ ⟨t1, t2⟩ ?_ ?_
  · rw [g3, t3]; exact T.cup_intw b
  · rw [g3, t3]; exact T.cup_intw' b

/-- **The intertwining identities of the images hold** (`intwReqW`). -/
theorem idOK_intwReqW : ∀ e ∈ intwReqW s (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  simp only [Cols.intwReqW, colLay, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨h1, h2⟩ := idOK_intw_cup hB T hsl ht hc_l hdecl false
    simp only [Cols.intwIdsW, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  · obtain ⟨h1, h2⟩ := idOK_intw_cup hB T hsl ht hc_l hdecl true
    simp only [Cols.intwIdsW, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2

/-- **The decoding identity of the tested word holds** (`decReqC`, the decoded span). -/
theorem idOK_decReqC (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y)) :
    ∀ e ∈ decReqC s (colLay T s N s.kdim) (oddPull cc), s.IdOK A e := by
  intro e he
  simp only [Cols.decReqC, List.mem_singleton] at he
  subst he
  have hne : List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false) ≠ [] := by
    simp only [ne_eq, List.replicate_eq_nil_iff]; positivity
  have ED := ev_dec hB T hsl
  have EJ := ev_encLit hB T hsl ht hc_l (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
  rw [List.map_replicate, List.map_replicate, olc_of_ne hne, List.length_replicate] at EJ
  have EP := ev_oddPull cc (A := A) (iota_sizes hdecl hiota)
  rw [sortEM_eq hdecl hiota, carIso_eS hiota, card_litC] at EP
  have E := ev_mul (ev_mul ED EJ 0 0) EP 0 0
  have hq : (oddPull cc).2 = litQ cc * litQ cc := by simp [oddPull, sq]
  have ER := ev_sizes (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (oddPull cc).2 0) hq rfl
  refine Shape.idOK_of_ev E ER ?_
  rw [hq, fmul_assoc]
  exact congrArg _ T.dec_left

end EncDecl


/-! ### The unit laws on encodings -/

section UnitMat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d}

/-- **The left unitor on an encoding fixed by the projection**: `λ (η ⋆ J) = J`. -/
theorem UnitL.mat {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitL r η X) {n : ℕ} {J : FM}
    (hJb : Boxed (r.osz X) n J) (hJ : fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) J = J) :
    fmul (r.osz X) (r.osz (𝟙_ C ⊗ X)) (1 * n) (r.read (λ_ X).hom) (tensorEnc r (𝟙_ C) X 1 n η J) = J := by
  have e := tensorEnc_fmul (r := r) (𝟙_ C) X (n := 1) (n' := r.osz X) (m := 1) (m' := n) η (r.fP (r.ol X))
    (fid 1) J
  rw [fmul_fid_right hηb, hJ, fkron_one_left hJb] at e
  have h1 := hX.2.1
  simp only [Nat.one_mul] at h1 e ⊢
  rw [fmul_fid_right (fProgram_boxed X)] at h1
  rw [← e, ← fmul_assoc, h1, hJ]

/-- **The right unitor on an encoding fixed by the projection**: `ρ (J ⋆ η) = J`. -/
theorem UnitR.mat {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitR r η X) {n : ℕ} {J : FM}
    (hJb : Boxed (r.osz X) n J) (hJ : fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) J = J) :
    fmul (r.osz X) (r.osz (X ⊗ 𝟙_ C)) (n * 1) (r.read (ρ_ X).hom) (tensorEnc r X (𝟙_ C) n 1 J η) = J := by
  have e := tensorEnc_fmul (r := r) X (𝟙_ C) (n := r.osz X) (n' := 1) (m := n) (m' := 1) (r.fP (r.ol X)) η
    J (fid 1)
  rw [fmul_fid_right hηb, hJ, fkron_one_right hJb] at e
  have h1 := hX.2.1
  simp only [Nat.mul_one] at h1 e ⊢
  rw [fmul_fid_right (fProgram_boxed X)] at h1
  rw [← e, ← fmul_assoc, h1, hJ]

end UnitMat

section UnitLetter

variable {s : Shape} {A : ℕ → FM} {M : Model s A}

local notation "ev" => Ev (s.mat A) s.rows s.cols
local notation "dm" => M.r.dim

/-- **The unit law of the projection of a letter, on the left**, from the identity `λ (η̂ ⋆ 1_c) = 1_c` of
`unitPIds`. -/
theorem unitL_of_idOK (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas)
    {eta c : ℕ} (h0 : ActSz s 0) (hc : ActSz s c) (hcn : c ≤ s.ncode) (her : s.rows eta = s.kdim)
    (hec : s.cols eta = 1)
    (hid : s.IdOK A (lactTok s.view bas c ++ projTok s.view 0 c ++ [(2, 0, 0)] ++
      ([(0, eta, 0)] ++ [(1, s.cdim c, 0)] ++ [(3, 0, 0)]) ++ [(2, 0, 0)], [(1, s.cdim c, 0)]))
    {X : M.C} (hX : M.r.ol X = [c]) : UnitL M.r (s.mat A eta) X := by
  have hd0 := dim_zero M
  have hcd : s.cdim c = dm c := (M.dim_eq c hcn).symm
  have Ea := lactTok_ev M hk hb hc hcn
  have Ep := ev_sizes (projTok_evc M hk h0 hc (Nat.zero_le _) hcn) (by rw [hd0]) (by rw [hd0])
  have E1 := ev_mul Ea Ep 0 0
  have Ei : ev [(1, s.cdim c, 0)] (dm c, dm c, fid (dm c)) := ev_congr (ev_id _ 0) (by rw [hcd])
  have Ee := ev_kron (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) eta 0) her hec) Ei 0 0
  have E := ev_mul E1 Ee 0 0
  obtain ⟨-, -, hv⟩ := idOK_val hid E Ei
  rw [fbox_of_boxed (boxed_fmul _ _ _ _ _), Nat.one_mul, fbox_of_boxed (boxed_fid _)] at hv
  have hfP : M.r.fP (M.r.ol X) = fid (dm c) := by rw [hX, M.fProgram_single]
  have hread : fmul (M.r.osz X) (M.r.osz (𝟙_ M.C ⊗ X)) (1 * M.r.osz X) (M.r.read (λ_ X).hom)
      (tensorEnc M.r (𝟙_ M.C) X 1 (M.r.osz X) (s.mat A eta) (M.r.fP (M.r.ol X))) = M.r.fP (M.r.ol X) := by
    rw [hfP]
    refine Eq.trans ?_ hv
    have hol : M.r.ol (𝟙_ M.C ⊗ X) = [0, c] := by rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq, hX]; rfl
    rw [M.r.read_leftUnitor, tensorEnc]
    simp only [mL, FlatCat.osz, hol, hX, M.r.ol_unit, M.u_eq]
    have hidem := fP_idem (r := M.r) (𝟙_ M.C ⊗ X)
    simp only [FlatCat.osz, hol] at hidem
    rw [← fmul_assoc, fmul_assoc _ _ _ _ _ (M.r.fP [0, c]) (M.r.fP [0, c]), hidem]
    simp only [szL_cons, szL_nil, Nat.mul_one, hd0, Nat.one_mul]
    congr 2
    · rw [RowsEnc.fActL_eq_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [M.fProgram_single, fmul_fid_right (boxed_lact (c := c) M hcn (Finset.mem_range.1 hi))]
    · rw [M.fProgram_cons _ _ (List.cons_ne_nil _ _)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [M.fProgram_single, szL_cons, szL_nil, Nat.mul_one]
      rw [fmul_fid_right (boxed_ract (c := 0) M (Nat.zero_le _) hi'),
        fmul_fid_right (boxed_lact (c := c) M hcn hi'), hd0]
  have hb' : Boxed (M.r.osz X) (1 * M.r.osz X) (M.r.fP (M.r.ol X)) := by
    rw [Nat.one_mul]; exact fProgram_boxed X
  have hfix : fmul (M.r.osz (𝟙_ M.C ⊗ X)) (M.r.osz (𝟙_ M.C ⊗ X)) (1 * M.r.osz X) (M.r.fP (M.r.ol (𝟙_ M.C ⊗ X)))
      (tensorEnc M.r (𝟙_ M.C) X 1 (M.r.osz X) (s.mat A eta) (M.r.fP (M.r.ol X))) =
      tensorEnc M.r (𝟙_ M.C) X 1 (M.r.osz X) (s.mat A eta) (M.r.fP (M.r.ol X)) := by
    unfold tensorEnc; exact fProgram_fmul_fP _ _
  have h := Intw.of_unitary (n := 1 * M.r.osz X) (λ_ X).hom (λ_ X).inv (Iso.hom_inv_id _)
    (M.d.adjoint_leftUnitor _) hfix hb' hread
  unfold UnitL
  simpa only [Nat.one_mul] using h

/-- **The unit law of the projection of a letter, on the right**, from the identity `ρ (1_c ⋆ η̂) = 1_c` of
`unitPIds`. -/
theorem unitR_of_idOK (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas)
    {eta c : ℕ} (h0 : ActSz s 0) (hc : ActSz s c) (hcn : c ≤ s.ncode) (her : s.rows eta = s.kdim)
    (hec : s.cols eta = 1)
    (hid : s.IdOK A (ractTok s.view bas c ++ projTok s.view c 0 ++ [(2, 0, 0)] ++
      ([(1, s.cdim c, 0)] ++ [(0, eta, 0)] ++ [(3, 0, 0)]) ++ [(2, 0, 0)], [(1, s.cdim c, 0)]))
    {X : M.C} (hX : M.r.ol X = [c]) : UnitR M.r (s.mat A eta) X := by
  have hd0 := dim_zero M
  have hcd : s.cdim c = dm c := (M.dim_eq c hcn).symm
  have Ea := ractTok_ev M hk hb hc hcn
  have Ep := ev_sizes (projTok_evc M hk hc h0 hcn (Nat.zero_le _)) (by rw [hd0]) (by rw [hd0])
  have E1 := ev_mul Ea Ep 0 0
  have Ei : ev [(1, s.cdim c, 0)] (dm c, dm c, fid (dm c)) := ev_congr (ev_id _ 0) (by rw [hcd])
  have Ee := ev_kron Ei (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) eta 0) her hec) 0 0
  have E := ev_mul E1 Ee 0 0
  obtain ⟨-, -, hv⟩ := idOK_val hid E Ei
  rw [fbox_of_boxed (boxed_fmul _ _ _ _ _), Nat.mul_one, fbox_of_boxed (boxed_fid _)] at hv
  have hfP : M.r.fP (M.r.ol X) = fid (dm c) := by rw [hX, M.fProgram_single]
  have hread : fmul (M.r.osz X) (M.r.osz (X ⊗ 𝟙_ M.C)) (M.r.osz X * 1) (M.r.read (ρ_ X).hom)
      (tensorEnc M.r X (𝟙_ M.C) (M.r.osz X) 1 (M.r.fP (M.r.ol X)) (s.mat A eta)) = M.r.fP (M.r.ol X) := by
    rw [hfP]
    refine Eq.trans ?_ hv
    have hol : M.r.ol (X ⊗ 𝟙_ M.C) = [c, 0] := by rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq, hX]; rfl
    rw [M.r.read_rightUnitor, tensorEnc]
    simp only [mL, FlatCat.osz, hol, hX, M.r.ol_unit, M.u_eq, List.singleton_append]
    have hidem := fP_idem (r := M.r) (X ⊗ 𝟙_ M.C)
    simp only [FlatCat.osz, hol] at hidem
    rw [← fmul_assoc, fmul_assoc _ _ _ _ _ (M.r.fP [c, 0]) (M.r.fP [c, 0]), hidem]
    simp only [szL_cons, szL_nil, Nat.mul_one, hd0]
    congr 2
    · rw [RowsEnc.fActR_eq_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [M.fProgram_single, fmul_fid_right (boxed_ract (c := c) M hcn (Finset.mem_range.1 hi))]
    · rw [M.fProgram_cons _ _ (List.cons_ne_nil _ _)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [M.fProgram_single, szL_cons, szL_nil, Nat.mul_one]
      rw [fmul_fid_right (boxed_ract (c := c) M hcn hi'),
        fmul_fid_right (boxed_lact (c := 0) M (Nat.zero_le _) hi'), hd0]
  have hb' : Boxed (M.r.osz X) (M.r.osz X * 1) (M.r.fP (M.r.ol X)) := by
    rw [Nat.mul_one]; exact fProgram_boxed X
  have hfix : fmul (M.r.osz (X ⊗ 𝟙_ M.C)) (M.r.osz (X ⊗ 𝟙_ M.C)) (M.r.osz X * 1) (M.r.fP (M.r.ol (X ⊗ 𝟙_ M.C)))
      (tensorEnc M.r X (𝟙_ M.C) (M.r.osz X) 1 (M.r.fP (M.r.ol X)) (s.mat A eta)) =
      tensorEnc M.r X (𝟙_ M.C) (M.r.osz X) 1 (M.r.fP (M.r.ol X)) (s.mat A eta) := by
    unfold tensorEnc; exact fProgram_fmul_fP _ _
  have h := Intw.of_unitary (n := M.r.osz X * 1) (ρ_ X).hom (ρ_ X).inv (Iso.hom_inv_id _)
    (M.d.adjoint_rightUnitor _) hfix hb' hread
  unfold UnitR
  simpa only [Nat.mul_one] using h

end UnitLetter

/-! ### The identities of the carriers -/

section Carriers

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s.dims.length)

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht hc_l

/-- **The identities of a carrier hold** (`sortIds`): its encoding is fixed by the projection of its letter and
satisfies the decoded unitor identities. -/
theorem idOK_sortIds_carrier (b : Bool) :
    ∀ e ∈ sortIds s (basIdx N s.kdim) (N + s.kdim) ([cL b], N + s.kdim + 1 + b.toNat), s.IdOK A e := by
  intro e he
  have hk := hB.kpos
  have hb := basisOK_tab T hsl
  have h0 := hB.actSz 0 (Nat.zero_le _)
  have hc := hB.actSz (cL b) (hc_l b).2
  have hcn : cL b ≤ s.ncode := Shape.le_ncode (hc_l b).2
  have heta := eta_facts hB T hsl ht
  have Ej := ev_j hB T hsl b
  have hcb : ∀ c ∈ [cL b], c ≠ 0 ∧ c ≤ s.dims.length := fun c hcc => by
    rw [List.mem_singleton.1 hcc]; exact hc_l b
  have hX : hB.model.r.ol (real (gl hB.model.R hB.model.D) (s.canonG [cL b])) = [cL b] := by
    have h := (Cols.ol_canonG (M := hB.model) hcb).1
    rwa [olc_of_ne (by simp)] at h
  have hosz : hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG [cL b])) = Db.dimU (cL b) := by
    show szL hB.model.r.dim (hB.model.r.ol _) = _
    rw [hX]
    simp only [szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    rfl
  have hosz0 : hB.model.r.osz (𝟙_ hB.model.C) = s.kdim := by
    show szL hB.model.r.dim (hB.model.r.ol _) = _
    rw [Cols.ol_unitC]
    simp only [szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    exact dim_zero hB.model
  have hfP : hB.model.r.fP (hB.model.r.ol (real (gl hB.model.R hB.model.D) (s.canonG [cL b]))) =
      fid (Db.dimU (cL b)) := by
    rw [hX]; exact hB.model.fProgram_single _
  have hJb : Boxed (hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG [cL b]))) (litQ cc) (T.enc b) := by
    rw [hosz]; exact T.enc_boxed b
  have hJ : fmul (hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG [cL b])))
      (hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG [cL b]))) (litQ cc)
      (hB.model.r.fP (hB.model.r.ol (real (gl hB.model.R hB.model.D) (s.canonG [cL b])))) (T.enc b) = T.enc b := by
    rw [hfP, hosz]; exact fmul_fid_left (T.enc_boxed b)
  have Ej' : ev [(0, N + s.kdim + 1 + b.toNat, 0)]
      (hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG [cL b])), litQ cc, T.enc b) :=
    ev_sizes Ej hosz.symm rfl
  have Eeta : ev [(0, N + s.kdim, 0)] (hB.model.r.osz (𝟙_ hB.model.C), 1, s.mat A (N + s.kdim)) :=
    ev_sizes (ev_mat _ 0) (by rw [heta.1, hosz0]) heta.2.1
  have hηb : Boxed (hB.model.r.osz (𝟙_ hB.model.C)) 1 (s.mat A (N + s.kdim)) := by
    have h := boxed_mat (s := s) (A := A) (N + s.kdim)
    rw [heta.1, heta.2.1] at h
    rw [hosz0]; exact h
  have hU := Shape.idOK_unitPIds hk hB.actionChecks hb h0 hc (hc_l b).2 heta
  have hok : ActOK (s := s) [cL b] := hB.actOK fun c hcc => (hcb c hcc).2
  have hok0 : ActOK (s := s) ([0] ++ [cL b]) := hB.actOK fun c hcc => by
    rcases List.mem_append.1 hcc with hcc | hcc
    · rw [List.mem_singleton.1 hcc]; exact Nat.zero_le _
    · exact (hcb c hcc).2
  have hok1 : ActOK (s := s) ([cL b] ++ [0]) := hB.actOK fun c hcc => by
    rcases List.mem_append.1 hcc with hcc | hcc
    · exact (hcb c hcc).2
    · rw [List.mem_singleton.1 hcc]; exact Nat.zero_le _
  simp only [Cols.sortIds, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · have EI : ev (tFP s [cL b]) (Db.dimU (cL b), Db.dimU (cL b), fid (Db.dimU (cL b))) :=
      ev_congr (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.cdim (cL b)) 0) (by rw [hB.dimU])
    have E := ev_mul EI Ej 0 0
    rw [List.append_assoc] at E
    exact Shape.idOK_of_ev E Ej (congrArg _ (fmul_fid_left (T.enc_boxed b)))
  · have hL := unitL_of_idOK (M := hB.model) hk hb h0 hc hcn heta.1 heta.2.1
      (hU _ List.mem_cons_self) hX
    have Lu := rd_lu hk hb h0 (real (gl hB.model.R hB.model.D) (s.canonG [cL b])) (by rw [hX]; simp)
      (by rw [hX]; exact hok)
    rw [hX] at Lu
    have Star := ev_star hk Cols.ol_unitC hX (by simp) hok0 Eeta Ej'
    have E := ev_sizes (ev_mul Lu Star 0 0) rfl (Nat.one_mul _)
    refine Shape.idOK_of_ev E Ej' ?_
    exact congrArg _ (UnitL.mat hηb hL hJb hJ)
  · have hR := unitR_of_idOK (M := hB.model) hk hb h0 hc hcn heta.1 heta.2.1
      (hU _ (List.mem_cons_of_mem _ List.mem_cons_self)) hX
    have Ru := rd_ru hk hb h0 (real (gl hB.model.R hB.model.D) (s.canonG [cL b])) (by rw [hX]; simp)
      (by rw [hX]; exact hok)
    rw [hX] at Ru
    have Star := ev_star hk hX Cols.ol_unitC (by simp) hok1 Ej' Eeta
    have E := ev_sizes (ev_mul Ru Star 0 0) rfl (Nat.mul_one _)
    refine Shape.idOK_of_ev E Ej' ?_
    exact congrArg _ (UnitR.mat hηb hR hJb hJ)

/-- **The identities of the carriers hold** (`sortReq`). -/
theorem idOK_sortReq : ∀ e ∈ sortReq s (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  simp only [Cols.sortReq, colLay, litLC, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at he
  rcases he with he | he
  · exact idOK_sortIds_carrier hB T hsl ht hc_l false e he
  · exact idOK_sortIds_carrier hB T hsl ht hc_l true e he

end Carriers

end SymPlGH.Decision.Compile.Bal.OddCol
