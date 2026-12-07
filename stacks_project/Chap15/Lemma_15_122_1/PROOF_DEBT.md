# API Rationale: Lemma 15.122.1

| Recalled API | Design reason |
|---|---|
| `IsRegularLocalRing.subsingletonPicardGroup_localizationAway` | The Picard group of a principal localization of a regular local ring is trivial, stated as a subsingleton instance for direct class equality. |
| `IsRegularLocalRing.uniqueFactorizationMonoid` | The regular-local UFD theorem supplies the structural input behind principal-localization Picard triviality. |

The UFD structure and the Picard conclusion are separate layers.  The conclusion does not choose
trivializations of individual invertible modules; it asserts uniqueness of their Picard classes.
