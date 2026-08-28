# Six-sphere formalizations

This repository contains four Lean developments and their Comparator challenges:

- `HomotopyGroupsOfSpheres`
- `HopfProblem`
- `NoExoticSixSphere`
- `SmoothSixDPoincare`

Each solution has a root module such as `HopfProblem.lean` and supporting files
under the matching directory. Comparator inputs live under
`ComparatorChallenges/`, for example `ComparatorChallenges/HopfProblem.lean`
and `ComparatorChallenges/HopfProblem.json`.

The project uses Lean and Mathlib v4.33.0. Build everything with:

```sh
lake build
```

Run an individual comparison with:

```sh
lake exe comparator ComparatorChallenges/HopfProblem.json
```
