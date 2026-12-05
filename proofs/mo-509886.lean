import OMAStatements.S_mo_509886

open CategoryTheory CategoryTheory.Limits

/-- In a sifted category, the forgetful functor from an under category is final. -/
private theorem underFinal {J : Type*} [Category J] [IsSifted J] (j : J) :
    (Under.forget j).Final := by
  constructor
  intro x
  let pack (a : StructuredArrow (j, x) (Functor.diag J)) :
      StructuredArrow x (Under.forget j) :=
    StructuredArrow.mk (Y := Under.mk a.hom.1) a.hom.2
  have : IsConnected (StructuredArrow (j, x) (Functor.diag J)) := Functor.Final.out _
  have : Nonempty (StructuredArrow x (Under.forget j)) := ⟨pack (Classical.arbitrary _)⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro A f hf a b
  have preserved (s t : StructuredArrow (j, x) (Functor.diag J)) (g : s ⟶ t) :
      f (pack s) = f (pack t) :=
    hf (StructuredArrow.homMk
      (Under.homMk g.right (congrArg Prod.fst (StructuredArrow.w g)))
      (congrArg Prod.snd (StructuredArrow.w g)))
  exact constant_of_preserves_morphisms (f ∘ pack) preserved
    (StructuredArrow.mk (Y := a.right.right) (a.right.hom, a.hom))
    (StructuredArrow.mk (Y := b.right.right) (b.right.hom, b.hom))

-- The diagram only needs to attain a largest rank.
private theorem hasColimitAtMaximalRank {C J : Type*} [Category C] [Category J] [IsSifted J]
    (F : J ⥤ C) (rank : C → ℕ)
    (grows : ∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y)
    (endo : ∀ (X : C) (f : X ⟶ X), f = 𝟙 X)
    (j : J) (maximal : ∀ k, rank (F.obj k) ≤ rank (F.obj j)) : HasColimit F := by
  have := underFinal j
  have : IsConnected (Under j) := isConnected_of_hasInitial _
  -- Every object reached from j has the same image as j.
  have same (a : Under j) : F.obj a.right = F.obj j :=
    by_contra fun h ↦ (not_lt_of_ge (maximal a.right)) (grows (F.map a.hom) (Ne.symm h))
  have transport {X Y : C} (f : X ⟶ Y) (h : X = Y) : f = eqToHom h := by
    subst Y
    simpa using endo X f
  let equiv : Under.forget j ⋙ F ≅ (Functor.const (Under j)).obj (F.obj j) :=
    NatIso.ofComponents (fun a ↦ eqToIso (same a)) (fun {a b} g ↦ by
      change F.map g.right ≫ eqToHom (same b) = eqToHom (same a) ≫ 𝟙 _
      rw [transport (F.map g.right) ((same a).trans (same b).symm)]
      simp)
  have : HasColimit (Under.forget j ⋙ F) := hasColimit_of_iso equiv
  exact Functor.Final.hasColimit_of_comp (Under.forget j)

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  classical
  intro C _ _ _ rank grows endo J _ _ F
  have : Nonempty J := IsSifted.nonempty
  obtain ⟨_, ⟨j, rfl⟩, maximal⟩ :=
    Set.exists_max_image (Set.range F.obj) rank (Set.toFinite _) (Set.range_nonempty _)
  exact hasColimitAtMaximalRank F rank grows endo j (fun k ↦ maximal _ ⟨k, rfl⟩)
